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

public import AnningErdos

/-!
# Controls

* The axiom audit would catch a `sorry`: `#print axioms` reports `sorryAx` for an unproved
  statement.
* The hypotheses can hold together, so the theorem is not vacuous: the points of the plane with
  integer first coordinate and second coordinate zero form an infinite set with integer distances.
* "Infinite" cannot be dropped: the right triangle with sides 3, 4 and 5 has integer distances and
  its corners are not on a line.
-/

open EuclideanSpace

/-- The Euclidean plane. -/
local notation "E²" => EuclideanSpace ℝ (Fin 2)

public theorem unproved : ∀ S : Set E², S.Finite := by
  sorry

/-- info: 'unproved' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unproved

/-- The point `(x, y)` of the plane. -/
noncomputable def pt (x y : ℝ) : E² := !₂[x, y]

theorem dist_pt (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt x₁ y₁) (pt x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [pt, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- The integer points of the first axis: an infinite set with integer distances. -/
theorem hypotheses_hold :
    (Set.range fun n : ℤ => pt n 0).Infinite ∧
      ∀ p ∈ Set.range (fun n : ℤ => pt n 0), ∀ q ∈ Set.range (fun n : ℤ => pt n 0),
        ∃ n : ℤ, dist p q = (n : ℝ) := by
  refine ⟨Set.infinite_range_of_injective fun m n h => ?_, ?_⟩
  · have := congrArg (fun p : E² => p 0) h
    simpa [pt] using this
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    refine ⟨|m - n|, ?_⟩
    rw [dist_pt, sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    push_cast
    ring_nf

/-- A distance of the plane that is a whole number. -/
theorem dist_pt_eq {x₁ y₁ x₂ y₂ : ℝ} (k : ℤ) (hk : 0 ≤ k)
    (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = (k : ℝ) ^ 2) : dist (pt x₁ y₁) (pt x₂ y₂) = k := by
  rw [dist_pt, h, Real.sqrt_sq (by exact_mod_cast hk)]

/-- The 3-4-5 triangle has integer distances. -/
theorem triangle_integer_distances :
    ∀ p ∈ ({pt 0 0, pt 3 0, pt 0 4} : Set E²), ∀ q ∈ ({pt 0 0, pt 3 0, pt 0 4} : Set E²),
      ∃ n : ℤ, dist p q = (n : ℝ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl)
  all_goals first
    | (refine ⟨0, dist_pt_eq 0 le_rfl ?_⟩; norm_num; done)
    | (refine ⟨3, dist_pt_eq 3 (by norm_num) ?_⟩; norm_num; done)
    | (refine ⟨4, dist_pt_eq 4 (by norm_num) ?_⟩; norm_num; done)
    | (refine ⟨5, dist_pt_eq 5 (by norm_num) ?_⟩; norm_num)

/-- The corners of the 3-4-5 triangle are not on a line. The proof doesn't need `a ≠ b`. -/
theorem triangle_not_collinear :
    ¬ ∃ a b : E², a ≠ b ∧
      ({pt 0 0, pt 3 0, pt 0 4} : Set E²) ⊆ {x | ∃ t : ℝ, x = a + t • (b - a)} := by
  rintro ⟨a, b, -, h⟩
  obtain ⟨t₀, h₀⟩ := h (by simp : pt 0 0 ∈ ({pt 0 0, pt 3 0, pt 0 4} : Set E²))
  obtain ⟨t₁, h₁⟩ := h (by simp : pt 3 0 ∈ ({pt 0 0, pt 3 0, pt 0 4} : Set E²))
  obtain ⟨t₂, h₂⟩ := h (by simp : pt 0 4 ∈ ({pt 0 0, pt 3 0, pt 0 4} : Set E²))
  have e : ∀ (k : Fin 2) (t : ℝ) (x y : ℝ), pt x y = a + t • (b - a) →
      (pt x y) k = a k + t * (b k - a k) := by
    intro k t x y hxy
    rw [hxy]
    simp
  have a0 := e 0 _ _ _ h₀
  have a1 := e 1 _ _ _ h₀
  have b0 := e 0 _ _ _ h₁
  have b1 := e 1 _ _ _ h₁
  have c0 := e 0 _ _ _ h₂
  have c1 := e 1 _ _ _ h₂
  simp [pt] at a0 a1 b0 b1 c0 c1
  -- Moving along the line from the first corner to the other two gives `3 * 4 = 0`.
  have e3 : (t₁ - t₀) * (b 0 - a 0) = 3 := by linarith
  have e0 : (t₂ - t₀) * (b 0 - a 0) = 0 := by linarith
  have f0 : (t₁ - t₀) * (b 1 - a 1) = 0 := by linarith
  have f4 : (t₂ - t₀) * (b 1 - a 1) = 4 := by linarith
  have h : (12 : ℝ) = 0 := by
    linear_combination (-(t₂ - t₀) * (b 1 - a 1)) * e3 - 3 * f4 + ((t₁ - t₀) * (b 1 - a 1)) * e0
  norm_num at h
