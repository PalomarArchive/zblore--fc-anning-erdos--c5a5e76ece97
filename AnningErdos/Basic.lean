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

public import Mathlib

/-!
# The Anning–Erdős theorem

An infinite set of points in the plane whose pairwise distances are all integers lies on a line.

The proof is the classical one. Suppose `S` is infinite with integer distances and `A`, `B`, `C` in
`S` are not on a line. For a point `P` of `S`, the differences `|PA| - |PB|` and `|PA| - |PC|` are
integers, bounded by `|AB|` and `|AC|`, so they take finitely many values. It is enough to show
that for each pair of values `(i, j)` only finitely many points `P` have them
(`finite_of_dist_sub`).

Write `u = B - A`, `w = C - A` and `r = |PA|`. Expanding `|PB|² = (r - i)²` gives the inner
product of `P - A` with `u` as an affine function of `r`, and the same for `w`
(`inner_eq_of_dist_sub`). Since `u` and `w` span the plane, `P - A = x₀ + r • v` for fixed vectors
`x₀` and `v`. Then `r² = ‖x₀ + r • v‖²` is a quadratic equation in `r`. If infinitely many points
had the pair `(i, j)`, it would have infinitely many roots, so all its coefficients would vanish.
That forces `x₀ = 0` and `‖v‖ = 1`, and then `u = i • v` and `w = j • v`, so `u` and `w` would be
parallel.
-/

@[expose] public section

open Polynomial

namespace AnningErdos

/-- The Euclidean plane. -/
local notation "E²" => EuclideanSpace ℝ (Fin 2)

/-- Two linearly independent vectors span the plane, so a vector orthogonal to both is zero. -/
theorem eq_zero_of_inner_eq_zero {u w z : E²} (hli : LinearIndependent ℝ ![u, w])
    (hu : inner ℝ z u = 0) (hw : inner ℝ z w = 0) : z = 0 := by
  have hrange : Set.range ![u, w] = {u, w} := by
    ext x
    simp [eq_comm, or_comm]
  have hspan : Submodule.span ℝ ({u, w} : Set E²) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← hrange, finrank_span_eq_card hli, finrank_euclideanSpace_fin]
    simp
  have hz : z ∈ Submodule.span ℝ ({u, w} : Set E²) := hspan ▸ Submodule.mem_top
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hz
  have hzz : inner ℝ z z = 0 := by
    calc inner ℝ z z = inner ℝ z (a • u + b • w) := by rw [hab]
      _ = 0 := by rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hu, hw]; ring
  exact inner_self_eq_zero.1 hzz

/-- If `|PA| - |PB| = i`, the inner product of `P - A` with `B - A` is an affine function of
`|PA|`. -/
theorem inner_eq_of_dist_sub {A B P : E²} {i : ℝ} (h : dist P A - dist P B = i) :
    inner ℝ (P - A) (B - A) = (‖B - A‖ ^ 2 - i ^ 2 + 2 * i * dist P A) / 2 := by
  have h1 : dist P B = dist P A - i := by linarith
  have h2 : ‖(P - A) - (B - A)‖ ^ 2 =
      ‖P - A‖ ^ 2 - 2 * inner ℝ (P - A) (B - A) + ‖B - A‖ ^ 2 :=
    norm_sub_sq_real _ _
  have h3 : (P - A) - (B - A) = P - B := by abel
  rw [h3, ← dist_eq_norm, ← dist_eq_norm, h1] at h2
  linear_combination (1 / 2 : ℝ) * h2

/-- If `A`, `B` and `C` are not on a line (that is, `B - A` and `C - A` are linearly
independent), only finitely many points `P` have `|PA| - |PB| = i` and `|PA| - |PC| = j`. -/
theorem finite_of_dist_sub {A B C : E²} (hli : LinearIndependent ℝ ![B - A, C - A]) (i j : ℝ) :
    {P : E² | dist P A - dist P B = i ∧ dist P A - dist P C = j}.Finite := by
  set u := B - A
  set w := C - A
  set T := {P : E² | dist P A - dist P B = i ∧ dist P A - dist P C = j}
  have key : ∀ P ∈ T, inner ℝ (P - A) u = (‖u‖ ^ 2 - i ^ 2 + 2 * i * dist P A) / 2 ∧
      inner ℝ (P - A) w = (‖w‖ ^ 2 - j ^ 2 + 2 * j * dist P A) / 2 :=
    fun P hP => ⟨inner_eq_of_dist_sub hP.1, inner_eq_of_dist_sub hP.2⟩
  -- The distance to `A` determines a point of `T`.
  have inj : Set.InjOn (fun P => dist P A) T := by
    intro P hP Q hQ hPQ
    simp only at hPQ
    have e : P - Q = (P - A) - (Q - A) := by abel
    refine sub_eq_zero.1 (eq_zero_of_inner_eq_zero hli ?_ ?_)
    · rw [e, inner_sub_left, (key P hP).1, (key Q hQ).1, hPQ]; ring
    · rw [e, inner_sub_left, (key P hP).2, (key Q hQ).2, hPQ]; ring
  by_contra hT
  obtain ⟨P₁, hP₁, P₂, hP₂, hne⟩ := Set.Infinite.nontrivial hT
  have hsub : dist P₂ A - dist P₁ A ≠ 0 :=
    sub_ne_zero.2 fun h => hne (inj hP₁ hP₂ h.symm)
  -- The direction `v` along which `P - A` moves as `|PA|` grows.
  set v : E² := (dist P₂ A - dist P₁ A)⁻¹ • ((P₂ - A) - (P₁ - A)) with hv_def
  have hvu : inner ℝ v u = i := by
    rw [hv_def, real_inner_smul_left, inner_sub_left, (key P₂ hP₂).1, (key P₁ hP₁).1]
    field_simp
    ring
  have hvw : inner ℝ v w = j := by
    rw [hv_def, real_inner_smul_left, inner_sub_left, (key P₂ hP₂).2, (key P₁ hP₁).2]
    field_simp
    ring
  set x₀ : E² := (P₁ - A) - dist P₁ A • v with hx₀_def
  have hx₀u : inner ℝ x₀ u = (‖u‖ ^ 2 - i ^ 2) / 2 := by
    rw [hx₀_def, inner_sub_left, real_inner_smul_left, hvu, (key P₁ hP₁).1]
    ring
  have hx₀w : inner ℝ x₀ w = (‖w‖ ^ 2 - j ^ 2) / 2 := by
    rw [hx₀_def, inner_sub_left, real_inner_smul_left, hvw, (key P₁ hP₁).2]
    ring
  have rep : ∀ P ∈ T, P - A = x₀ + dist P A • v := by
    intro P hP
    refine sub_eq_zero.1 (eq_zero_of_inner_eq_zero hli ?_ ?_)
    · rw [inner_sub_left, inner_add_left, real_inner_smul_left, hx₀u, hvu, (key P hP).1]; ring
    · rw [inner_sub_left, inner_add_left, real_inner_smul_left, hx₀w, hvw, (key P hP).2]; ring
  -- `|PA|` is a root of a quadratic for every `P` in `T`.
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ‖v‖ ^ 2 - 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 * inner ℝ x₀ v := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ‖x₀‖ ^ 2 := ⟨_, rfl⟩
  set p : ℝ[X] := Polynomial.C a * X ^ 2 + Polynomial.C b * X + Polynomial.C c with hp_def
  have hroot : ∀ P ∈ T, p.IsRoot (dist P A) := by
    intro P hP
    have hsq : ‖x₀ + dist P A • v‖ ^ 2 = dist P A ^ 2 := by
      rw [← rep P hP, dist_eq_norm]
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow,
      sq_abs] at hsq
    simp only [hp_def, IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X, ha, hb, hc]
    linear_combination hsq
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    exact ((Set.Infinite.image inj) hT).mono (by
      rintro _ ⟨P, hP, rfl⟩
      exact hroot P hP)
  have c0 : c = 0 := by
    simpa [hp_def] using congrArg (fun q : ℝ[X] => q.coeff 0) hp
  have c2 : a = 0 := by
    simpa [hp_def] using congrArg (fun q : ℝ[X] => q.coeff 2) hp
  have hx₀ : x₀ = 0 := by
    rw [hc] at c0
    simpa using c0
  have hu2 : ‖u‖ ^ 2 = i ^ 2 := by
    have := hx₀u
    rw [hx₀, inner_zero_left] at this
    linarith
  have hw2 : ‖w‖ ^ 2 = j ^ 2 := by
    have := hx₀w
    rw [hx₀, inner_zero_left] at this
    linarith
  have hv : ‖v‖ ^ 2 = 1 := by linarith
  -- So `u = i • v` and `w = j • v`, which makes `u` and `w` parallel.
  have hu_eq : u = i • v := by
    have h : ‖u - i • v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm, hvu, hu2, hv]
      ring
    exact sub_eq_zero.1 (by simpa using h)
  have hw_eq : w = j • v := by
    have h : ‖w - j • v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm, hvw, hw2, hv]
      ring
    exact sub_eq_zero.1 (by simpa using h)
  have hu0 : u ≠ 0 := hli.ne_zero 0
  have hi : i ≠ 0 := by
    rintro rfl
    exact hu0 (by rw [hu_eq, zero_smul])
  have hdep : j • u + (-i) • w = 0 := by
    rw [hu_eq, hw_eq]
    module
  exact hi (neg_eq_zero.1 ((LinearIndependent.pair_iff.1 hli) j (-i) hdep).2)

/-- **The Anning–Erdős theorem.** An infinite set of points in the plane with all pairwise
distances integers lies on a line. -/
theorem anning_erdos (S : Set E²) (hinf : S.Infinite)
    (hd : ∀ p ∈ S, ∀ q ∈ S, ∃ n : ℤ, dist p q = (n : ℝ)) :
    ∃ a b : E², a ≠ b ∧ S ⊆ {x | ∃ t : ℝ, x = a + t • (b - a)} := by
  obtain ⟨a, ha, b, hb, hab⟩ := Set.Infinite.nontrivial hinf
  refine ⟨a, b, hab, fun c hc => ?_⟩
  by_contra hcl
  -- `a`, `b` and `c` are not on a line.
  have hli : LinearIndependent ℝ ![b - a, c - a] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero, smul_eq_zero] at hst
      rcases hst with hs | hs
      · exact ⟨hs, rfl⟩
      · exact absurd (sub_eq_zero.1 hs).symm hab
    · exfalso
      apply hcl
      refine ⟨-s / t, ?_⟩
      have h : t • (c - a) = -s • (b - a) := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right hst
      have h' : c - a = (-s / t) • (b - a) := by
        rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ ht, one_smul]
      rw [← h']
      abel
  -- Every point of `S` has one of finitely many pairs of distance differences.
  obtain ⟨N, hN⟩ := hd a ha b hb
  obtain ⟨M, hM⟩ := hd a ha c hc
  have hbound : ∀ {x y : E²} {n₁ n₂ K : ℤ}, dist x y = K → ∀ {P : E²},
      dist P x = n₁ → dist P y = n₂ → n₁ - n₂ ∈ Set.Icc (-K) K := by
    intro x y n₁ n₂ K hK P h₁ h₂
    have h := abs_dist_sub_le x y P
    rw [dist_comm x P, dist_comm y P, h₁, h₂, hK, ← Int.cast_sub, ← Int.cast_abs,
      Int.cast_le] at h
    exact abs_le.1 h
  have hcover : S ⊆ ⋃ i ∈ Set.Icc (-N) N, ⋃ j ∈ Set.Icc (-M) M,
      {P : E² | dist P a - dist P b = (i : ℝ) ∧ dist P a - dist P c = (j : ℝ)} := by
    intro P hP
    obtain ⟨n₁, h₁⟩ := hd P hP a ha
    obtain ⟨n₂, h₂⟩ := hd P hP b hb
    obtain ⟨n₃, h₃⟩ := hd P hP c hc
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨n₁ - n₂, hbound hN h₁ h₂, n₁ - n₃, hbound hM h₁ h₃, ?_, ?_⟩
    · rw [h₁, h₂]; push_cast; ring
    · rw [h₁, h₃]; push_cast; ring
  exact hinf (((Set.finite_Icc _ _).biUnion fun i _ =>
    (Set.finite_Icc _ _).biUnion fun j _ => finite_of_dist_sub hli _ _).subset hcover)

end AnningErdos
