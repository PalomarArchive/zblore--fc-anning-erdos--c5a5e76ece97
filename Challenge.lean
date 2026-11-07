/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib

/-!
# The Anning–Erdős theorem

Formal Conjectures' statement `erdos_ulam_problem.variants.anning_erdos`, copied from
`FormalConjectures/Wikipedia/ErdosUlamProblem.lean` at commit
`2055e5adadae0b2e392365938faa82ef6f1464f0`, with its `category` and `AMS` attributes removed and
`Mathlib` imported in place of Formal Conjectures' own library. The statement uses nothing from
that library.

*Reference:* Anning, N. H. and Erdős, P. (1945). "Integral distances." *Bull. Amer. Math. Soc.*
51, pp. 598--600.
-/

@[expose] public section

open EuclideanSpace

namespace ErdosUlamProblem

/--
**Infinite integer-distance sets are collinear (Anning–Erdős 1945).**

Anning and Erdős proved that an infinite set of points in the plane with pairwise *integer*
distances must be contained in a line.

*Reference:* [AE45].
-/
theorem erdos_ulam_problem.variants.anning_erdos
    (S : Set (EuclideanSpace ℝ (Fin 2))) (hinf : S.Infinite)
    (hd : ∀ p ∈ S, ∀ q ∈ S, ∃ n : ℤ, dist p q = (n : ℝ)) :
    ∃ a b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧
      S ⊆ {x | ∃ t : ℝ, x = a + t • (b - a)} := by
  sorry

end ErdosUlamProblem
