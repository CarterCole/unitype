#!/usr/bin/env python3
"""The combinator birds, proved in Python.

Two kinds of proof live here. `combinators::identity`, `kestrel` and `kite` are
the birds themselves: they take no function, so they can be called over the
wire, and conform holds them to their free theorems. `combinator_test::explain`
checks every bird as a term instead: it unfolds the bird's derivation from
proofs/birds.json down to S and K, applies it to fresh variables, reduces it in
normal order, and compares the normal form with the bird's equation.

The harness this imports is generated: run `unitype gen` in the project first,
and it appears under generated/python.
"""

import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "generated", "python"))

from unitype_harness import unitype_main  # noqa: E402 — found by the line above

# Normal order can take a long time to say a term has no normal form, so it
# stops after this many contractions and says so. Every proof uses the same
# limit, and none of the birds that have a normal form come near it.
LIMIT = 1000

# The unfolding nests a term once per contraction at most, so this is depth
# enough for any reduction that stays under the limit.
sys.setrecursionlimit(10 * LIMIT)


class NoNormalForm(Exception):
    """Reduction went past the limit without stopping."""


# A term is a string, an atom (S, K, or a variable), or a pair (function,
# argument), an application.


def parse(text):
    tokens = re.findall(r"[()]|[^\s()]+", text)
    pos = 0

    def application():
        nonlocal pos
        term = None
        while pos < len(tokens) and tokens[pos] != ")":
            if tokens[pos] == "(":
                pos += 1
                arg = application()
                pos += 1  # the closing parenthesis
            else:
                arg = tokens[pos]
                pos += 1
            term = arg if term is None else (term, arg)
        return term

    return application()


def show(term):
    if isinstance(term, str):
        return term
    head, args = spine(term)
    return " ".join([head] + [f"({show(a)})" if isinstance(a, tuple) else a for a in args])


def spine(term):
    args = []
    while isinstance(term, tuple):
        term, arg = term
        args.append(arg)
    return term, args[::-1]


def apply_all(head, args):
    for arg in args:
        head = (head, arg)
    return head


def unfold(term, table):
    """Replaces every bird by its derivation, until only S and K are left."""
    if isinstance(term, tuple):
        return (unfold(term[0], table), unfold(term[1], table))
    return unfold(table[term], table) if term in table else term


def normalize(term):
    """Normal order: contract the head redex while there is one, then normalize
    the arguments from left to right. It reaches the normal form whenever the
    term has one."""
    steps = 0

    def go(term):
        nonlocal steps
        while True:
            head, args = spine(term)
            if head == "S" and len(args) >= 3:
                x, y, z = args[:3]
                term = apply_all(((x, z), (y, z)), args[3:])
            elif head == "K" and len(args) >= 2:
                term = apply_all(args[0], args[2:])
            else:
                return apply_all(head, [go(a) for a in args])
            steps += 1
            if steps > LIMIT:
                raise NoNormalForm

    return go(term)


def load_birds():
    with open(os.path.join(HERE, "birds.json"), encoding="utf-8") as f:
        return json.load(f)["birds"]


BIRDS = load_birds()


def explain(name):
    table = {}
    for bird in BIRDS:
        if bird["name"] == name:
            break
        # S and K are their own derivations: they are what everything unfolds to.
        if bird["derivation"] != bird["symbol"]:
            table[bird["symbol"]] = parse(bird["derivation"])
    else:
        raise ValueError(f"no bird named {name!r}")
    term = apply_all(unfold(parse(bird["derivation"]), table), list(bird["vars"]))
    try:
        normal = normalize(term)
    except NoNormalForm:
        return {"held": False, "reason": "no_normal_form", "normal_form": None}
    held = "body" in bird and normal == parse(bird["body"])
    return {"held": held, "reason": None if held else "mismatch", "normal_form": show(normal)}


def identity(a):
    return a


def kestrel(a, b):
    return a


def kite(a, b):
    return b


if __name__ == "__main__":
    unitype_main(
        {
            "combinator_test.explain": explain,
            "combinators.identity": identity,
            "combinators.kestrel": kestrel,
            "combinators.kite": kite,
        }
    )
