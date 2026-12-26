//! Whether source text parses in the language it says it is written in.
//!
//! `str[code "python"]` only claims a language. `str[code "python", valid]`
//! holds the claim to the language's own grammar wherever a value crosses a
//! boundary, so a value of that type is a program the language can read, and a
//! signature that needs one, a compiler's input for instance, can say so and
//! be handed nothing else. Text that does not parse is still a `str[code
//! "python"]`: it is annotated as unchecked rather than refused.
//!
//! What is checked is syntax and nothing more. Text that parses may still not
//! compile: names are not resolved and types are not checked. Grammars are
//! tree-sitter's, which recover from errors, so a parse is refused when the
//! tree they build holds an error or a missing token.

use tree_sitter::{Language, Node, Parser};

/// The programming languages this build has a grammar for, by the name `code`
/// gives them.
pub const LANGUAGES: &[&str] = &["c#", "go", "haskell", "nix", "python", "rust", "typescript"];

/// Whether `valid` can be said of this language.
pub fn knows(name: &str) -> bool {
    grammar(name).is_some()
}

fn grammar(name: &str) -> Option<Language> {
    Some(match name {
        "python" => tree_sitter_python::LANGUAGE.into(),
        "rust" => tree_sitter_rust::LANGUAGE.into(),
        "go" => tree_sitter_go::LANGUAGE.into(),
        "typescript" => tree_sitter_typescript::LANGUAGE_TYPESCRIPT.into(),
        "haskell" => tree_sitter_haskell::LANGUAGE.into(),
        "nix" => tree_sitter_nix::LANGUAGE.into(),
        "c#" => tree_sitter_c_sharp::LANGUAGE.into(),
        _ => return None,
    })
}

/// Why `text` is not a program in the language `name`.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum SyntaxError {
    /// This build has no grammar for the language.
    #[error("no grammar for {0:?}")]
    UnknownLanguage(String),
    /// The text does not parse, first at this line and column (from 1).
    #[error("syntax error at line {line}, column {column}")]
    Invalid {
        /// Where the first fault is.
        line: usize,
        /// Where the first fault is.
        column: usize,
    },
}

/// Parses `text` as `name` and says where it first fails to.
pub fn check(name: &str, text: &str) -> Result<(), SyntaxError> {
    let language = grammar(name).ok_or_else(|| SyntaxError::UnknownLanguage(name.to_string()))?;
    let mut parser = Parser::new();
    parser
        .set_language(&language)
        .map_err(|_| SyntaxError::UnknownLanguage(name.to_string()))?;
    let Some(tree) = parser.parse(text, None) else {
        return Err(SyntaxError::Invalid { line: 1, column: 1 });
    };
    let root = tree.root_node();
    if !root.has_error() {
        return Ok(());
    }
    let at = first_fault(root).unwrap_or(root).start_position();
    Err(SyntaxError::Invalid {
        line: at.row + 1,
        column: at.column + 1,
    })
}

fn first_fault(node: Node<'_>) -> Option<Node<'_>> {
    if node.is_error() || node.is_missing() {
        return Some(node);
    }
    let mut cursor = node.walk();
    node.children(&mut cursor)
        .filter(|child| child.has_error() || child.is_missing())
        .find_map(first_fault)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_language_accepts_a_program_and_refuses_a_broken_one() {
        let cases = [
            ("python", "def f(x):\n    return x + 1\n", "def f(x:\n    return"),
            ("rust", "fn main() { let x = 1; }", "fn main( { let x = ; }"),
            ("go", "package main\nfunc main() {}\n", "package main\nfunc main( {"),
            ("typescript", "const x: number = 1;", "const x: = ;"),
            ("haskell", "main :: IO ()\nmain = print 1\n", "main = = print"),
            ("nix", "{ x = 1; y = [ 2 3 ]; }", "{ x = ; "),
            ("c#", "class A { int F() { return 1; } }", "class A { int F( { return }"),
        ];
        for (name, good, bad) in cases {
            assert_eq!(check(name, good), Ok(()), "{name}");
            assert!(
                matches!(check(name, bad), Err(SyntaxError::Invalid { .. })),
                "{name}"
            );
        }
    }

    #[test]
    fn a_fault_is_placed_by_line() {
        assert_eq!(
            check("python", "x = 1\ny = )\n"),
            Err(SyntaxError::Invalid { line: 2, column: 1 })
        );
    }

    #[test]
    fn every_listed_language_has_a_grammar() {
        assert!(LANGUAGES.iter().all(|l| knows(l)));
        assert!(!knows("cobol"));
    }
}

#[cfg(test)]
mod type_tests {
    use crate::ir::Type;
    use crate::ir::sugar::parse_type_sugar;

    fn ty(s: &str) -> Type {
        serde_json::from_value(parse_type_sugar(s).unwrap()).unwrap()
    }

    #[test]
    fn valid_is_its_own_type_that_fits_where_plain_code_does() {
        let plain = ty(r#"str[code "python"]"#);
        let valid = ty(r#"str[code "python", valid]"#);
        assert_eq!(valid.to_string(), r#"str[code "python", valid]"#);
        assert_ne!(
            crate::canon::local_hash(&plain),
            crate::canon::local_hash(&valid)
        );
        let ws = crate::check::check_workspace(crate::Workspace::default()).unwrap();
        assert!(ws.is_subtype(&valid, &plain));
        assert!(!ws.is_subtype(&plain, &valid));
    }

    #[test]
    fn plain_code_keeps_the_address_it_had() {
        // `valid` is left out of the wire form when false, so nothing that
        // was addressed before moves.
        let json = serde_json::to_string(&Type::String.in_code("nix")).unwrap();
        assert!(!json.contains("valid"), "{json}");
    }
}
