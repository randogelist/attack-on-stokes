import OddZetaConditional.Zeta3DeterminantAlgebra
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Normalized reciprocal-cube annihilators at every finite order

The actual determinant vanishes at its rational root, hence its moment matrix
has a nonzero rational kernel vector. A kernel vector with coefficient sum
zero would remain in the kernel at every value of `X`, contradicting the
proved nonzero slope. Normalization therefore gives the desired annihilator.
The same argument proves uniqueness.

PREPARED_SOURCE: static review only; no Lean execution or certification is
claimed. These finite results do not prove an analytic error estimate or a
cofinal arithmetic certificate.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3AnnihilatorExistence

open Zeta3ReciprocalCubes

private theorem exists_kernel_vector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hdet : A.det = 0) : ∃ c : Fin n → ℚ, c ≠ 0 ∧ A.mulVec c = 0 := by
  classical
  by_contra h
  have hker : ∀ c : Fin n → ℚ, A.mulVec c = 0 → c = 0 := by
    intro c hc
    by_contra hc0
    exact h ⟨c, hc0, hc⟩
  have hinj : Function.Injective A.mulVec := by
    intro c d hcd
    apply sub_eq_zero.mp
    apply hker
    rw [Matrix.mulVec_sub, hcd, sub_self]
  have hunit : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp
      (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  exact hunit.ne_zero hdet

private theorem det_eq_zero_of_kernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (c : Fin n → ℚ) (hc : c ≠ 0) (hker : A.mulVec c = 0) : A.det = 0 := by
  classical
  by_contra hdet
  have hinj : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_iff.mpr
      (Matrix.linearIndependent_cols_of_det_ne_zero hdet)
  apply hc
  apply hinj
  simpa using hker

/-- Exact readout of one row of the moment-matrix product. -/
theorem momentMatrix_mulVec_apply {n : ℕ} (X : ℚ)
    (c : Fin (n + 1) → ℚ) (j : Fin (n + 1)) :
    (momentMatrix n X).mulVec c j = X * (∑ i, c i) -
      ∑ i, c i * harmonic 3 (i.val + j.val) := by
  change (∑ i, (X - harmonic 3 (j.val + i.val)) * c i) = _
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm j.val i.val, mul_comm]

theorem momentMatrix_mulVec_shift {n : ℕ} (X Y : ℚ)
    (c : Fin (n + 1) → ℚ) (j : Fin (n + 1)) :
    (momentMatrix n X).mulVec c j = (momentMatrix n Y).mulVec c j +
      (X - Y) * (∑ i, c i) := by
  rw [momentMatrix_mulVec_apply X c j, momentMatrix_mulVec_apply Y c j]
  ring

/-- A nonzero kernel vector cannot have coefficient sum zero: otherwise
both `momentDet 3 n 0` and `momentDet 3 n 1` would vanish. -/
theorem kernel_sum_ne_zero {n : ℕ} (X : ℚ) (c : Fin (n + 1) → ℚ)
    (hc : c ≠ 0) (hker : (momentMatrix n X).mulVec c = 0) :
    (∑ i, c i) ≠ 0 := by
  intro hsum
  have hall (Y : ℚ) : (momentMatrix n Y).mulVec c = 0 := by
    funext j
    change (momentMatrix n Y).mulVec c j = 0
    rw [momentMatrix_mulVec_shift Y X c j]
    simp only [hker, Pi.zero_apply, hsum, mul_zero, add_zero]
  have h0 : momentDet 3 n 0 = 0 :=
    det_eq_zero_of_kernel (momentMatrix n 0) c hc (hall 0)
  have h1 : momentDet 3 n 1 = 0 :=
    det_eq_zero_of_kernel (momentMatrix n 1) c hc (hall 1)
  apply Zeta3DeterminantAlgebra.momentDet_slope_ne_zero n
  rw [h1, h0, sub_self]

private theorem kernel_harmonic_readout {n : ℕ} (X : ℚ)
    (c : Fin (n + 1) → ℚ) (hker : (momentMatrix n X).mulVec c = 0)
    (j : Fin (n + 1)) :
    (∑ i, c i * harmonic 3 (i.val + j.val)) = X * (∑ i, c i) := by
  have h := congrFun hker j
  rw [momentMatrix_mulVec_apply] at h
  change X * (∑ i, c i) - (∑ i, c i * harmonic 3 (i.val + j.val)) = 0 at h
  exact (sub_eq_zero.mp h).symm

/-- Adjacent zero rows give the reciprocal-cube annihilation equations. -/
theorem kernel_annihilates {n : ℕ} (X : ℚ) (c : Fin (n + 1) → ℚ)
    (hker : (momentMatrix n X).mulVec c = 0) (j : ℕ) (hj : j < n) :
    (∑ i, c i / (((i.val + j + 1 : ℕ) : ℚ) ^ 3)) = 0 := by
  let k : Fin n := ⟨j, hj⟩
  have h0 := kernel_harmonic_readout X c hker k.castSucc
  have h1 := kernel_harmonic_readout X c hker k.succ
  change (∑ i, c i * harmonic 3 (i.val + j)) = X * (∑ i, c i) at h0
  change (∑ i, c i * harmonic 3 (i.val + (j + 1))) = X * (∑ i, c i) at h1
  have hstep := shifted_harmonic_succ c j
  rw [h0, h1] at hstep
  linarith

/-- A normalized rational reciprocal-cube annihilator exists at every order.
All determinant and nonzero-slope inputs are discharged by the imported
finite-algebra theorems. -/
theorem exists_normalizedCubeAnnihilator (n : ℕ) :
    ∃ c : Fin (n + 1) → ℚ, IsNormalizedCubeAnnihilator c := by
  classical
  have hdet : (momentMatrix n (determinantRoot 3 n)).det = 0 :=
    Zeta3DeterminantAlgebra.momentDet_determinantRoot_eq_zero n
  obtain ⟨c, hc, hker⟩ := exists_kernel_vector _ hdet
  have hsum := kernel_sum_ne_zero (determinantRoot 3 n) c hc hker
  let u : Fin (n + 1) → ℚ := fun i => c i / (∑ l, c l)
  refine ⟨u, ?_⟩
  constructor
  · change (∑ i, c i / (∑ l, c l)) = 1
    rw [← Finset.sum_div, div_self hsum]
  · intro j hj
    change (∑ i, (c i / (∑ l, c l)) /
      (((i.val + j + 1 : ℕ) : ℚ) ^ 3)) = 0
    calc
      _ = (∑ i, c i / (((i.val + j + 1 : ℕ) : ℚ) ^ 3)) / (∑ l, c l) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        simp only [div_eq_mul_inv]
        ring
      _ = 0 := by
        rw [kernel_annihilates (determinantRoot 3 n) c hker j hj, zero_div]

/-- Two normalized annihilators have a kernel-vector difference with sum zero,
so the already proved nonzero-sum property forces their equality. -/
theorem normalizedCubeAnnihilator_unique {n : ℕ} (c d : Fin (n + 1) → ℚ)
    (hc : IsNormalizedCubeAnnihilator c)
    (hd : IsNormalizedCubeAnnihilator d) : c = d := by
  have hkc := momentMatrix_mulVec_eq_zero c hc
  have hkd := momentMatrix_mulVec_eq_zero d hd
  rw [Zeta3DeterminantAlgebra.candidate_eq_determinantRoot c hc] at hkc
  rw [Zeta3DeterminantAlgebra.candidate_eq_determinantRoot d hd] at hkd
  have hker : (momentMatrix n (determinantRoot 3 n)).mulVec (c - d) = 0 := by
    rw [Matrix.mulVec_sub, hkc, hkd, sub_self]
  have hsum : (∑ i, (c - d) i) = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib,
      hc.normalized, hd.normalized, sub_self]
  by_contra hcd
  exact (kernel_sum_ne_zero (determinantRoot 3 n) (c - d)
    (sub_ne_zero.mpr hcd) hker) hsum

theorem existsUnique_normalizedCubeAnnihilator (n : ℕ) :
    ∃! c : Fin (n + 1) → ℚ, IsNormalizedCubeAnnihilator c := by
  obtain ⟨c, hc⟩ := exists_normalizedCubeAnnihilator n
  refine ⟨c, hc, ?_⟩
  intro d hd
  exact normalizedCubeAnnihilator_unique d c hd hc

/-- A canonical choice of the uniquely determined rational coefficients. -/
def coefficients (n : ℕ) : Fin (n + 1) → ℚ :=
  Classical.choose (exists_normalizedCubeAnnihilator n)

theorem coefficients_spec (n : ℕ) : IsNormalizedCubeAnnihilator (coefficients n) :=
  Classical.choose_spec (exists_normalizedCubeAnnihilator n)

theorem coefficients_candidate_eq_root (n : ℕ) :
    candidate (coefficients n) = determinantRoot 3 n :=
  Zeta3DeterminantAlgebra.candidate_eq_determinantRoot
    (coefficients n) (coefficients_spec n)

end AttackOnZeta.Zeta3AnnihilatorExistence
