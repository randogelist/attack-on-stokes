import OddZeta.Uniform10r3.Spine.Reflections

/-! Initial moment matching transfers in both directions along a quadratic factor. -/
noncomputable section
namespace UniformOddZeta

open Polynomial

private theorem matching_scale (S : Submodule ℝ Poly) (a : ℝ) {P : Poly}
    (h : P ∈ S) : Polynomial.C a * P ∈ S := by
  rw [← Polynomial.smul_eq_C_mul]
  exact S.smul_mem a h

private theorem matching_unscale (S : Submodule ℝ Poly) {a : ℝ} {P : Poly}
    (ha : a ≠ 0) (h : Polynomial.C a * P ∈ S) : P ∈ S := by
  rw [← Polynomial.smul_eq_C_mul] at h
  have hu := S.smul_mem a⁻¹ h
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at hu
  exact hu

private theorem matching_sum (S : Submodule ℝ Poly) (P : Poly) (n : ℕ)
    (h : ∀ i < n, Polynomial.X ^ i ∈ S) :
    (∑ i ∈ Finset.range n, Polynomial.C (P.coeff i) * Polynomial.X ^ i) ∈ S := by
  refine S.sum_mem ?_
  intro i hi
  exact matching_scale S _ (h i (Finset.mem_range.mp hi))

/-- The even powers and the first D odd powers span all degrees at most 2D. -/
theorem low_span (S : Submodule ℝ Poly) (D : ℕ)
    (he : ∀ i : ℕ, Polynomial.X ^ (2*i) ∈ S)
    (ho : ∀ i < D, Polynomial.X ^ (2*i+1) ∈ S) :
    ∀ P : Poly, P.natDegree ≤ 2*D → P ∈ S := by
  intro P hp
  rw [P.as_sum_range_C_mul_X_pow' (n := 2 * D + 1) (by omega)]
  refine matching_sum S P _ ?_
  intro i hi
  by_cases h : i % 2 = 0
  · rw [show i = 2 * (i / 2) by omega]
    exact he _
  · rw [show i = 2 * (i / 2) + 1 by omega]
    exact ho (i / 2) (by omega)

/-- The nonzero subleading coefficient recovers the next odd power. -/
theorem match_down (S : Submodule ℝ Poly) (D : ℕ) (A : Poly)
    (ha : A ∈ S) (hd : A.natDegree = 2*D+2) (hn : A.nextCoeff ≠ 0)
    (he : ∀ i : ℕ, Polynomial.X ^ (2*i) ∈ S)
    (hl : ∀ P : Poly, P.natDegree ≤ 2*D → P ∈ S) :
    ∀ P : Poly, P.natDegree ≤ 2*D+2 → P ∈ S := by
  have hc : A.coeff (2 * D + 1) ≠ 0 := by
    have hh := (Polynomial.nextCoeff_ne_zero.mp hn).2
    rw [show A.natDegree - 1 = 2 * D + 1 by omega] at hh
    exact hh
  have hsum := matching_sum S A (2 * D + 1) (by
    intro i hi
    apply hl
    rw [Polynomial.natDegree_X_pow]
    omega)
  have ht : (Polynomial.X : Poly) ^ (2 * D + 2) ∈ S := by
    rw [show 2 * D + 2 = 2 * (D + 1) by omega]
    exact he _
  have top := matching_scale S (A.coeff (2 * D + 2)) ht
  have eqA := A.as_sum_range_C_mul_X_pow' (n := 2 * D + 1 + 1 + 1) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at eqA
  rw [eqA] at ha
  have hsub := S.sub_mem ha top
  rw [add_sub_cancel_right] at hsub
  have hh := S.sub_mem hsub hsum
  rw [add_sub_cancel_left] at hh
  have hodd := matching_unscale S hc hh
  rw [show 2 * D + 2 = 2 * (D + 1) by omega]
  refine low_span S (D + 1) he ?_
  intro i hi
  by_cases h : i = D
  · subst i
    exact hodd
  · apply hl
    rw [Polynomial.natDegree_X_pow]
    omega

private theorem affine_expansion (R : Poly) (hr : R.natDegree < 2) :
    R = Polynomial.C (R.coeff 0) + Polynomial.C (R.coeff 1) * Polynomial.X := by
  have h := R.as_sum_range_C_mul_X_pow' (n := 0 + 1 + 1) hr
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
  simpa using h

/-- Divide by X²-b². The separator has a nonconstant affine remainder,
so the missing degree-one direction can be recovered in the quotient. -/
theorem match_up (S : Submodule ℝ Poly) (D : ℕ) (A : Poly) (b : ℝ)
    (ha : A ∈ S) (hd : A.natDegree = 2*D+2) (h0 : A.eval b = 0)
    (hn : A.eval (-b) ≠ 0) (he : ∀ i : ℕ, Polynomial.X ^ (2*i) ∈ S)
    (hl : ∀ P : Poly, P.natDegree ≤ 2*D → sqFactor b * P ∈ S) :
    ∀ P : Poly, P.natDegree ≤ 2*D → P ∈ S := by
  have hm : (sqFactor b).Monic := Polynomial.monic_X_pow_sub_C (b ^ 2) (n := 2) (by decide)
  have hdeg : (sqFactor b).natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (r := b ^ 2) (n := 2)
  have hne : sqFactor b ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at hdeg
    omega
  have remDegree (P : Poly) : (P %ₘ sqFactor b).natDegree < 2 := by
    have h := Polynomial.natDegree_modByMonic_lt P hm hne
    rwa [hdeg] at h
  have remMatch (P : Poly) (hp : P.natDegree ≤ 2 * D + 2) :
      P %ₘ sqFactor b ∈ S ↔ P ∈ S := by
    have hq : (P /ₘ sqFactor b).natDegree ≤ 2 * D := by
      rw [Polynomial.natDegree_divByMonic P hm, hdeg]
      omega
    have hmul := hl _ hq
    have hid := Polynomial.modByMonic_add_div P (sqFactor b)
    constructor
    · intro hr
      rw [← hid]
      exact S.add_mem hr hmul
    · intro hP
      rw [← hid] at hP
      have hh := S.sub_mem hP hmul
      rwa [add_sub_cancel_right] at hh
  have hc (z : ℝ) : Polynomial.C z ∈ S := by
    simpa using matching_scale S z (he 0)
  let R := A %ₘ sqFactor b
  have hR : R ∈ S := (remMatch A hd.le).mpr ha
  have haff : R = Polynomial.C (R.coeff 0) + Polynomial.C (R.coeff 1) * Polynomial.X :=
    affine_expansion R (remDegree A)
  have hval (x : ℝ) (hx : x ^ 2 = b ^ 2) : A.eval x = R.eval x := by
    have hz : (sqFactor b).eval x = 0 := by
      rw [sqFactor, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, hx, sub_self]
    conv_lhs => rw [← Polynomial.modByMonic_add_div A (sqFactor b)]
    rw [Polynomial.eval_add, Polynomial.eval_mul, hz, zero_mul, add_zero]
  have hlin : R.coeff 1 ≠ 0 := by
    intro hv
    rw [hv, map_zero, zero_mul, add_zero] at haff
    apply hn
    rw [← h0, hval (-b) (neg_sq b), hval b rfl, haff, Polynomial.eval_C,
      Polynomial.eval_C]
  rw [haff] at hR
  have hu := S.sub_mem hR (hc (R.coeff 0))
  rw [add_sub_cancel_left] at hu
  have hX : Polynomial.X ∈ S := matching_unscale S hlin hu
  intro P hp
  apply (remMatch P (by omega)).mp
  rw [affine_expansion _ (remDegree P)]
  exact S.add_mem (hc _) (matching_scale S _ hX)

end UniformOddZeta
