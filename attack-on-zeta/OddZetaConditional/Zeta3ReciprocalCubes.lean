import OddZetaConditional
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Reciprocal-cube annihilators for the existing zeta-three determinant

Prepared source, statically reviewed only; no Lean execution has been performed
for this module. The results below concern exact finite rational identities.
They neither construct annihilators for every order nor prove a cofinal
arithmetic certificate or the irrationality of zeta three.
-/

noncomputable section

namespace AttackOnZeta.Zeta3ReciprocalCubes

/-- Normalization and the first `n` reciprocal-cube annihilation equations. -/
structure IsNormalizedCubeAnnihilator {n : ℕ} (c : Fin (n + 1) → ℚ) : Prop where
  normalized : ∑ i, c i = 1
  annihilates : ∀ j : ℕ, j < n →
    (∑ i, c i / (((i.val + j + 1 : ℕ) : ℚ) ^ 3)) = 0

/-- The rational number selected by normalized annihilator coefficients. -/
def candidate {n : ℕ} (c : Fin (n + 1) → ℚ) : ℚ :=
  ∑ i, c i * harmonic 3 i.val

/-- The matrix already used by `momentDet 3 n`. -/
def momentMatrix (n : ℕ) (X : ℚ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  fun i j => X - harmonic 3 (i.val + j.val)

theorem harmonic_succ (w s : ℕ) :
    harmonic w (s + 1) = harmonic w s + 1 / (((s + 1 : ℕ) : ℚ) ^ w) := by
  simp only [harmonic, Finset.sum_range_succ]

/-- Shifting one harmonic index adds precisely one annihilation sum. -/
theorem shifted_harmonic_succ {n : ℕ} (c : Fin (n + 1) → ℚ) (j : ℕ) :
    (∑ i, c i * harmonic 3 (i.val + (j + 1))) =
      (∑ i, c i * harmonic 3 (i.val + j)) +
        ∑ i, c i / (((i.val + j + 1 : ℕ) : ℚ) ^ 3) := by
  calc
    _ = ∑ i, c i * (harmonic 3 (i.val + j) +
          1 / (((i.val + j + 1 : ℕ) : ℚ) ^ 3)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Nat.add_assoc, harmonic_succ]
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, div_eq_mul_inv, one_mul]

/-- All the shifted harmonic sums needed by the moment matrix are equal. -/
theorem shifted_harmonic_sum {n : ℕ} (c : Fin (n + 1) → ℚ)
    (hc : IsNormalizedCubeAnnihilator c) (j : ℕ) :
    j ≤ n → (∑ i, c i * harmonic 3 (i.val + j)) = candidate c := by
  induction j with
  | zero =>
      intro _
      simp only [Nat.add_zero, candidate]
  | succ j ih =>
      intro hj
      have hjn : j < n := Nat.lt_of_succ_le hj
      rw [shifted_harmonic_succ, ih (Nat.le_of_lt hjn),
        hc.annihilates j hjn, add_zero]

theorem coefficients_ne_zero {n : ℕ} (c : Fin (n + 1) → ℚ)
    (hc : IsNormalizedCubeAnnihilator c) : c ≠ 0 := by
  intro hc0
  have h : (0 : ℚ) = 1 := by simpa [hc0] using hc.normalized
  exact zero_ne_one h

/-- The annihilator is an actual nonzero kernel vector of the moment matrix. -/
theorem momentMatrix_mulVec_eq_zero {n : ℕ} (c : Fin (n + 1) → ℚ)
    (hc : IsNormalizedCubeAnnihilator c) :
    (momentMatrix n (candidate c)).mulVec c = 0 := by
  funext j
  change (∑ i, (candidate c - harmonic 3 (j.val + i.val)) * c i) = 0
  calc
    _ = candidate c * (∑ i, c i) -
        ∑ i, c i * harmonic 3 (i.val + j.val) := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.add_comm j.val i.val, mul_comm]
    _ = 0 := by
      rw [hc.normalized, mul_one,
        shifted_harmonic_sum c hc j.val (Nat.le_of_lt_succ j.isLt), sub_self]

/-- The rational candidate is a zero of the existing determinant. -/
theorem momentDet_candidate_eq_zero {n : ℕ} (c : Fin (n + 1) → ℚ)
    (hc : IsNormalizedCubeAnnihilator c) :
    momentDet 3 n (candidate c) = 0 := by
  classical
  change (momentMatrix n (candidate c)).det = 0
  by_contra hd
  have hinj : Function.Injective (momentMatrix n (candidate c)).mulVec :=
    Matrix.mulVec_injective_iff.mpr
      (Matrix.linearIndependent_cols_of_det_ne_zero hd)
  apply coefficients_ne_zero c hc
  apply hinj
  simpa using momentMatrix_mulVec_eq_zero c hc

/-- Identification with `determinantRoot` requires the affine identity and
nonzero slope. These two hypotheses are explicit; this module does not prove
the general affine identity or its nonzero-slope condition. -/
theorem candidate_eq_determinantRoot_of_affine {n : ℕ}
    (c : Fin (n + 1) → ℚ) (hc : IsNormalizedCubeAnnihilator c)
    (haffine : ∀ X : ℚ, momentDet 3 n X = momentDet 3 n 0 +
      (momentDet 3 n 1 - momentDet 3 n 0) * X)
    (hslope : momentDet 3 n 1 - momentDet 3 n 0 ≠ 0) :
    candidate c = determinantRoot 3 n := by
  have hz := momentDet_candidate_eq_zero c hc
  rw [haffine] at hz
  unfold determinantRoot
  apply (eq_div_iff hslope).2
  nlinarith [hz]

/-! ## Exact finite examples -/

def coefficientsOne : Fin 2 → ℚ := ![-1 / 7, 8 / 7]

def coefficientsTwo : Fin 3 → ℚ := ![217 / 4105, -4104 / 4105, 7992 / 4105]

theorem coefficientsOne_annihilator :
    IsNormalizedCubeAnnihilator (n := 1) coefficientsOne := by
  constructor
  · norm_num [coefficientsOne, Fin.sum_univ_succ]
  · intro j hj
    have hj0 : j = 0 := by omega
    subst j
    norm_num [coefficientsOne, Fin.sum_univ_succ]

theorem coefficientsTwo_annihilator :
    IsNormalizedCubeAnnihilator (n := 2) coefficientsTwo := by
  constructor
  · norm_num [coefficientsTwo, Fin.sum_univ_succ]
  · intro j hj
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl <;>
      norm_num [coefficientsTwo, Fin.sum_univ_succ]

theorem candidate_one : candidate coefficientsOne = (8 / 7 : ℚ) := by
  norm_num [candidate, coefficientsOne, Fin.sum_univ_succ, harmonic,
    Finset.sum_range_succ]

theorem candidate_two : candidate coefficientsTwo = (4887 / 4105 : ℚ) := by
  norm_num [candidate, coefficientsTwo, Fin.sum_univ_succ, harmonic,
    Finset.sum_range_succ]

/-- Direct finite calculation: no general affine-determinant input is used. -/
theorem determinantRoot_one : determinantRoot 3 1 = (8 / 7 : ℚ) := by
  have hdet (X : ℚ) : momentDet 3 1 X = (7 / 8 : ℚ) * X - 1 := by
    have hsource : momentDet 3 1 X =
        (Matrix.of (fun i j : Fin 2 => X - harmonic 3 (i.val + j.val))).det := rfl
    rw [hsource, Matrix.det_fin_two]
    norm_num [Matrix.of_apply, harmonic, Finset.sum_range_succ] <;> ring
  norm_num [determinantRoot, hdet]

/-- Direct finite calculation linking the order-two seed to the existing root. -/
theorem determinantRoot_two : determinantRoot 3 2 = (4887 / 4105 : ℚ) := by
  have hdet (X : ℚ) : momentDet 3 2 X = (4105 * X - 4887) / 373248 := by
    have hsource : momentDet 3 2 X =
        (Matrix.of (fun i j : Fin 3 => X - harmonic 3 (i.val + j.val))).det := rfl
    rw [hsource, Matrix.det_fin_three]
    norm_num [Matrix.of_apply, harmonic, Finset.sum_range_succ] <;> ring
  norm_num [determinantRoot, hdet]

end AttackOnZeta.Zeta3ReciprocalCubes
