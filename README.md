# The Anning–Erdős theorem, in Lean

A Lean 4 proof of `erdos_ulam_problem.variants.anning_erdos` from Google DeepMind's [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/2055e5adadae0b2e392365938faa82ef6f1464f0/FormalConjectures/Wikipedia/ErdosUlamProblem.lean) (pinned commit `2055e5ad`):

An infinite set of points in the plane whose pairwise distances are all whole numbers lies on a line.

Norman Anning and Paul Erdős proved this in 1945 ("Integral distances", Bull. Amer. Math. Soc. 51, 598–600). Formal Conjectures states it next to the Erdős–Ulam problem, which asks whether a dense set of points in the plane can have all its distances rational. That question is still open. So the audience is people working on distance problems in discrete geometry.

Formal Conjectures marks this statement `research solved`. It's classical and I claim no priority. What this adds is a machine-checked proof of Formal Conjectures' own statement. As far as I could find there's no other Lean proof of it. I searched GitHub, the Formal Conjectures pull requests and Mathlib on 7 Nov 2026, and found one related result: lean-genius proves a finiteness statement for integer-distance sets of bounded diameter, which is a different statement.

## The proof

The argument is Erdős's simpler proof, from his one-page note of the same year ("Integral distances", Bull. Amer. Math. Soc. 51, 996), as Wikipedia describes it. I haven't read the two 1945 papers themselves. Suppose A, B and C are points of the set that aren't on a line. For any other point P of the set, |PA| − |PB| is an integer between −|AB| and |AB|, so it takes finitely many values, and the same goes for |PA| − |PC|. So it's enough to show that only finitely many points P have a given pair of values.

Erdős uses the fact that two hyperbolas meet in at most four points. I avoid that and use a quadratic instead (`AnningErdos/Basic.lean`):

1. **Distances become inner products** (`inner_eq_of_dist_sub`). Write u = B − A, w = C − A and r = |PA|. Expanding |PB|² = (r − i)² makes the inner product of P − A with u an affine function of r, and the same goes for w.
2. **Two directions fix a point** (`eq_zero_of_inner_eq_zero`). u and w span the plane, so a vector with zero inner product with both is zero. So P − A = x₀ + r v for fixed vectors x₀ and v.
3. **A quadratic** (`finite_of_dist_sub`). Then r² = ‖x₀ + r v‖², a quadratic equation in r. If infinitely many points had the same pair of values, it would have infinitely many roots, so all its coefficients would be zero. That makes x₀ = 0 and ‖v‖ = 1, and then u = i v and w = j v, so A, B and C would be on a line after all.
4. **The theorem** (`anning_erdos`). Every point of the set lies in one of finitely many of these finite sets, so an infinite set can't have three points off a line. `AnningErdos/FormalTarget.lean` states it under Formal Conjectures' name.

## Files

- `Challenge.lean` is Formal Conjectures' statement, ending in `sorry`. It drops the attributes and imports Mathlib in place of Formal Conjectures' own library, as the statement uses nothing from it. It keeps Formal Conjectures' name, `ErdosUlamProblem.erdos_ulam_problem.variants.anning_erdos`.
- `Solution.lean` re-exports `AnningErdos`, which proves the statement under that name.

## Checks

- `scripts/check-fc-match.py` regenerates Challenge's code from Formal Conjectures at the pinned commit and requires an exact match. It pins the source file by SHA-256, and `--self-test` confirms that 20 altered files fail. This compares text. Formal Conjectures builds with Lean and Mathlib v4.33.1 and this repository with v4.35.0-rc3, and the script doesn't read what that file imports.
- `audit/Axioms.lean` uses `#guard_msgs` to require that the main result and key lemmas use only `propext`, `Classical.choice` and `Quot.sound`.
- `audit/Control.lean` confirms that the audit detects `sorry`, that the hypotheses can hold together (the whole-number points on a line), and that "infinite" can't be dropped (the corners of the 3-4-5 right triangle have whole-number distances and aren't on a line).
- `scripts/verify-comparator.sh` runs `lake comparator` in CI, which replays the proof through Lean's kernel, nanoda and con-ron. It needs Linux, so it doesn't run on my Windows machine.

## Building

Lean `v4.35.0-rc3` and Mathlib `5e0c4e5239cb0a2d86d68a884bf52cfd963fce22`. Formal Conjectures isn't a dependency.

```
lake exe cache get
lake build
lake env lean audit/Axioms.lean
lake env lean audit/Control.lean
python3 scripts/check-lean-sources.py
python3 scripts/check-fc-match.py --self-test
ruby scripts/validate-formalization.rb
```

## How it was made

I drafted the Lean with Claude Code. I've checked every line myself and can explain all of it.

## Licence

Apache 2.0. `Challenge.lean` copies Formal Conjectures' text, which is Apache 2.0 too, and keeps its header.
