#!/usr/bin/env python3
"""Check that Challenge.lean states Formal Conjectures' Anning–Erdős statement, and nothing else.

Palomar's Comparator checks that Solution proves the statement of Challenge.lean. This script checks
the other link: that Challenge.lean is Formal Conjectures' text.

The check regenerates Challenge.lean's code from Formal Conjectures'
`FormalConjectures/Wikipedia/ErdosUlamProblem.lean` at FC_COMMIT and requires an exact match.
Challenge.lean must be:

* a header comment, `module`, `public import Mathlib` and a module docstring, and nothing else
  (free-text comments may not contain `/-`, so nested comments cannot hide or expose code);
* then, character for character, the text that `expected_challenge` builds:
  `@[expose] public section`, Formal Conjectures' `open EuclideanSpace`,
  `namespace ErdosUlamProblem`, Formal Conjectures' statement
  `erdos_ulam_problem.variants.anning_erdos` with its docstring and without its `category`/`AMS`
  attribute, ending `by sorry`, then `end ErdosUlamProblem`.

The statement uses only Mathlib: no definition or instance of Formal Conjectures. So nothing else
from the file is copied, and the statement has Formal Conjectures' full name.

On the Formal Conjectures side the script requires the source file to have the SHA-256 recorded in
`FC_SHA256`, so any change to it, including a move of `FC_COMMIT`, fails until someone has read the
new text and updated the record. At this commit, read by hand, the text before the statement
contains:

* commands: `module`, the import, `@[expose] public section`, `open EuclideanSpace`, `namespace`;
* declarations: the definition `PairwiseRationalDistances`, the open statement
  `erdos_ulam_problem` and the test `erdos_ulam_problem.variants.line`.

It contains no notation, macro, `run_cmd`, `set_option`, `attribute` or `variable`, and the
statement uses none of those declarations.

What this script does not establish: it compares text. It does not read what that file imports.
`FormalConjecturesUtil` imports Mathlib and the `FormalConjecturesForMathlib` umbrella. Formal
Conjectures builds with Lean and Mathlib v4.33.1, this repository with Lean v4.35.0-rc3 and a later
Mathlib. So this is a check that the text is the same, not a proof that the text elaborates to the
same terms in Formal Conjectures' own environment.

Usage:
  check-fc-match.py [FC_CHECKOUT]   check; without an argument, download FC at FC_COMMIT
  check-fc-match.py --self-test [FC_CHECKOUT]
                                    check, then confirm that a list of altered Challenge and Formal
                                    Conjectures files all fail
  check-fc-match.py --print-expected [FC_CHECKOUT]
                                    print the code Challenge.lean must contain
"""
import hashlib
import re
import subprocess
import sys
import urllib.request
from pathlib import Path

FC_COMMIT = "2055e5adadae0b2e392365938faa82ef6f1464f0"
SOURCE = "FormalConjectures/Wikipedia/ErdosUlamProblem.lean"
# The source file at FC_COMMIT, with line endings normalised. See the module docstring.
FC_SHA256 = "c7d2ea072889b634409683eb916bef77b4466a6c7f41390e0da1f97fcdf3e6e3"
EXPOSE = "@[expose] public section\n"
OPEN = "open EuclideanSpace\n"
NS = "namespace ErdosUlamProblem\n"
ATTR = "@[category research solved, AMS 51 52]\n"
NAME = "erdos_ulam_problem.variants.anning_erdos"

ROOT = Path(__file__).resolve().parent.parent


class Mismatch(Exception):
    pass


def fetch(checkout):
    if checkout:
        out = subprocess.run(["git", "-C", checkout, "show", f"{FC_COMMIT}:{SOURCE}"],
                             capture_output=True, check=True).stdout
    else:
        url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{FC_COMMIT}/{SOURCE}"
        with urllib.request.urlopen(url) as r:
            out = r.read()
    return out.decode("utf8").replace("\r\n", "\n")


def statement(fc):
    if hashlib.sha256(fc.encode("utf8")).hexdigest() != FC_SHA256:
        raise Mismatch(f"{SOURCE}: differs from the text read at FC_COMMIT (SHA-256)")
    for needle in [EXPOSE, OPEN, NS]:
        if fc.count(needle) != 1:
            raise Mismatch(f"Formal Conjectures: {needle.strip()!r} not found exactly once")
    if EXPOSE + "\n" + OPEN + "\n" + NS not in fc:
        raise Mismatch("Formal Conjectures: the expose, open and namespace lines are not together")
    t = fc.index(f"\ntheorem {NAME}\n")
    s = fc.rindex("\n/--", 0, t) + 1
    e = fc.index("  sorry\n", t) + len("  sorry\n")
    block = fc[s:e]
    if block.count(ATTR) != 1:
        raise Mismatch(f"Formal Conjectures: {NAME} does not carry {ATTR.strip()}")
    return block.replace(ATTR, "").rstrip("\n")


def expected_challenge(fc):
    return (EXPOSE + "\n" + OPEN + "\n" + NS + "\n" + statement(fc)
            + "\n\nend ErdosUlamProblem\n")


# A comment ends at its first `-/`, as it does for Lean, and may not contain `/-`.
COMMENT_BODY = r"(?:(?!-/|/-)[\s\S])*"
PREAMBLE = re.compile(r"\A(?:/-" + COMMENT_BODY + r"-/\s*)?module\n\npublic import Mathlib\n\n"
                      r"/-!" + COMMENT_BODY + r"-/\n\n")


def check_file(path, text, expected):
    m = PREAMBLE.match(text)
    if not m:
        raise Mismatch(f"{path}: the preamble is not a header, `module`, `public import Mathlib` "
                       "and a module docstring")
    if text[m.end():] != expected:
        rest = text[m.end():]
        n = next((i for i, (x, y) in enumerate(zip(rest, expected)) if x != y),
                 min(len(rest), len(expected)))
        line = rest.count("\n", 0, n) + 1
        raise Mismatch(f"{path}: differs from Formal Conjectures' text at code line {line}")


def run(challenge, fc):
    check_file("Challenge.lean", challenge, expected_challenge(fc))


def mutations(challenge, fc):
    """Altered inputs, each of which must fail."""
    def sub(text, a, b):
        assert text.count(a) >= 1, a
        return text.replace(a, b, 1)
    c = challenge
    yield "Challenge: infinite dropped", sub(c, " (hinf : S.Infinite)", ""), fc
    yield "Challenge: integer weakened to rational", sub(c, "∃ n : ℤ, dist p q = (n : ℝ)", "∃ n : ℚ, dist p q = (n : ℝ)"), fc
    yield "Challenge: conclusion weakened", sub(c, "a ≠ b ∧\n      S ⊆", "a = a ∨\n      S ⊆"), fc
    yield "Challenge: the line changed", sub(c, "x = a + t • (b - a)", "x = a + t • b"), fc
    yield "Challenge: the plane changed", sub(c, "(S : Set (EuclideanSpace ℝ (Fin 2)))", "(S : Set (EuclideanSpace ℝ (Fin 3)))"), fc
    yield "Challenge: an extra hypothesis", sub(c, "(hinf : S.Infinite)", "(hinf : S.Infinite) (hS : S.Countable)"), fc
    yield "Challenge: the `open` dropped", sub(c, OPEN + "\n", ""), fc
    yield "Challenge: a notation added", sub(c, NS, NS + "\nlocal notation \"ℤ\" => ℚ\n"), fc
    yield "Challenge: the statement renamed", sub(c, f"theorem {NAME}", f"theorem {NAME}'"), fc
    yield "Challenge: the statement proved", sub(c, "  sorry\n", "  exact absurd rfl (by sorry)\n"), fc
    yield "Challenge: code before the expose line", sub(c, EXPOSE, "set_option autoImplicit true\n\n" + EXPOSE), fc
    yield "Challenge: code hidden in a nested comment", sub(c, "/-!", "/-! /- -/"), fc
    yield "Challenge: an extra theorem", c + "\ntheorem extra : True := trivial\n", fc
    yield "Challenge: an axiom after an early end of the docstring", sub(c, "-/\n\n" + EXPOSE, "-/\naxiom Injected : False\n-- -/\n\n" + EXPOSE), fc
    yield "Challenge: a different namespace", sub(c, NS, "namespace ErdosUlam\n"), fc
    yield "FC: a notation before the statement", c, sub(fc, "/--\n**Infinite integer-distance sets", "local notation \"ℤ\" => ℚ\n\n/--\n**Infinite integer-distance sets")
    yield "FC: a variable before the statement", c, sub(fc, "/--\n**Infinite integer-distance sets", "variable (extra : False)\ninclude extra\n\n/--\n**Infinite integer-distance sets")
    yield "FC: an extra attribute on the statement", c, sub(fc, ATTR, "@[category research solved, AMS 51 52, simp]\n")
    yield "FC: an extra import", c, sub(fc, EXPOSE, "public import Mathlib.Logic.Basic\n" + EXPOSE)
    yield "FC: the statement marked open", c, sub(fc, ATTR, "@[category research open, AMS 51 52]\n")


def main(argv):
    self_test = "--self-test" in argv
    printing = "--print-expected" in argv
    args = [a for a in argv if a not in ("--self-test", "--print-expected")]
    checkout = args[0] if args else None
    fc = fetch(checkout)
    if printing:
        sys.stdout.write(expected_challenge(fc))
        return 0
    challenge = (ROOT / "Challenge.lean").read_text(encoding="utf8")
    try:
        run(challenge, fc)
    except Mismatch as e:
        print(f"FAIL: {e}")
        return 1
    source = f"Formal Conjectures {'checkout ' + checkout if checkout else 'from GitHub'} at {FC_COMMIT}"
    print(f"OK: Challenge.lean is Formal Conjectures' statement, and nothing else ({source})")
    if not self_test:
        return 0
    count = 0
    for label, c, f in mutations(challenge, fc):
        count += 1
        try:
            run(c, f)
        except (Mismatch, ValueError) as e:
            print(f"  fails as it should: {label}: {e}")
            continue
        print(f"FAIL: self-test: {label} passed the check")
        return 1
    print(f"OK: self-test, all {count} altered files fail")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
