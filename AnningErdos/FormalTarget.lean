/-
Copyright 2026 Zayn Blore.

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

public import AnningErdos.Basic

/-!
# Formal Conjectures' statement

`erdos_ulam_problem.variants.anning_erdos` from
`FormalConjectures/Wikipedia/ErdosUlamProblem.lean`, under Formal Conjectures' name and with its
exact statement, which is the statement of `Challenge.lean`.
-/

@[expose] public section

open EuclideanSpace

namespace ErdosUlamProblem

/--
**Infinite integer-distance sets are collinear (Anning–Erdős 1945).**

Anning and Erdős proved that an infinite set of points in the plane with pairwise *integer*
distances must be contained in a line.
-/
theorem erdos_ulam_problem.variants.anning_erdos
    (S : Set (EuclideanSpace ℝ (Fin 2))) (hinf : S.Infinite)
    (hd : ∀ p ∈ S, ∀ q ∈ S, ∃ n : ℤ, dist p q = (n : ℝ)) :
    ∃ a b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧
      S ⊆ {x | ∃ t : ℝ, x = a + t • (b - a)} :=
  AnningErdos.anning_erdos S hinf hd

end ErdosUlamProblem
