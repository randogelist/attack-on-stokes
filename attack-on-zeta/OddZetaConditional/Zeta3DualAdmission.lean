import OddZetaConditional.Zeta3MomentQuadratic

/-!
# Exact matrix dual admission for the zeta-three determinant

The finite quadratic completion gives the precise positive-semidefinite and
positive-definite thresholds of the real moment matrix. It also identifies
the rank-one dual slack and the canonical negative-direction witness.

No actual zeta error enclosure or arithmetic cofinality is assumed or proved
here. The interval statements characterize those further obligations.

PREPARED_SOURCE: static review only; native elaboration is unobserved.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3DualAdmission

open scoped BigOperators Matrix
open Zeta3MomentQuadratic

private theorem momentMatrix_isHermitian (n : ℕ) (X : ℝ) :
    (momentMatrix n X).IsHermitian := by
  change (momentMatrix n X)ᴴ = momentMatrix n X
  ext i j
  simp [momentMatrix, Matrix.of_apply, Matrix.conjTranspose_apply, Nat.add_comm]

/-- Positive semidefiniteness starts exactly at the existing rational root. -/
theorem momentMatrix_posSemidef_iff (n : ℕ) (X : ℝ) :
    (momentMatrix n X).PosSemidef ↔ root n ≤ X := by
  constructor
  · intro hM
    have h : 0 ≤ energy X (coefficients n) := by
      simpa only [energy, star_trivial] using
        hM.dotProduct_mulVec_nonneg (coefficients n)
    rw [energy_coefficients] at h
    exact sub_nonneg.mp h
  · intro hX
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (momentMatrix_isHermitian n X)
    intro u
    have h : 0 ≤ energy X u := by
      rw [energy_completion]
      exact add_nonneg
        (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hX))
        (energy_zeroSum_nonneg 0 (centered u) (centered_sum u))
    simpa only [energy, star_trivial] using h

/-- Strict positive definiteness starts strictly above that root. -/
theorem momentMatrix_posDef_iff (n : ℕ) (X : ℝ) :
    (momentMatrix n X).PosDef ↔ root n < X := by
  classical
  constructor
  · intro hM
    have h : 0 < energy X (coefficients n) := by
      simpa only [energy, star_trivial] using
        hM.dotProduct_mulVec_pos (coefficients_ne_zero n)
    rw [energy_coefficients] at h
    exact sub_pos.mp h
  · intro hX
    apply Matrix.PosDef.of_dotProduct_mulVec_pos (momentMatrix_isHermitian n X)
    intro u hu
    have h : 0 < energy X u := by
      by_cases hs : (∑ i, u i) = 0
      · exact energy_zeroSum_pos X u hs hu
      · rw [energy_completion]
        exact add_pos_of_pos_of_nonneg
          (mul_pos (sq_pos_of_ne_zero hs) (sub_pos.mpr hX))
          (energy_zeroSum_nonneg 0 (centered u) (centered_sum u))
    simpa only [energy, star_trivial] using h

/-- Below the root the normalized annihilator itself is a negative direction. -/
theorem coefficients_energy_neg_iff (n : ℕ) (X : ℝ) :
    energy X (coefficients n) < 0 ↔ X < root n := by
  rw [energy_coefficients, sub_neg]

theorem negative_direction_iff (n : ℕ) (X : ℝ) :
    (∃ u : Fin (n + 1) → ℝ, energy X u < 0) ↔ X < root n := by
  classical
  constructor
  · rintro ⟨u, hu⟩
    by_contra hX
    have hM : (momentMatrix n X).PosSemidef :=
      (momentMatrix_posSemidef_iff n X).2 (not_lt.mp hX)
    have h : 0 ≤ energy X u := by
      simpa only [energy, star_trivial] using hM.dotProduct_mulVec_nonneg u
    exact (not_lt_of_ge h) hu
  · intro hX
    exact ⟨coefficients n, (coefficients_energy_neg_iff n X).2 hX⟩

/-- The all-ones rank-one matrix; it is not the identity matrix. -/
def onesMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun _ _ => 1

theorem onesMatrix_mulVec {n : ℕ} (u : Fin (n + 1) → ℝ) :
    (onesMatrix n) *ᵥ u = fun _ => ∑ i, u i := by
  funext j
  change (∑ i, (1 : ℝ) * u i) = ∑ i, u i
  simp only [one_mul]

theorem onesMatrix_energy {n : ℕ} (u : Fin (n + 1) → ℝ) :
    u ⬝ᵥ ((onesMatrix n) *ᵥ u) = (∑ i, u i) ^ 2 := by
  rw [onesMatrix_mulVec]
  change (∑ i, u i * (∑ j, u j)) = (∑ i, u i) ^ 2
  rw [← Finset.sum_mul, pow_two]

/-- Rank-one subtraction changes the quadratic form by the squared sum.
This identity is valid for an arbitrary real matrix of this size. -/
theorem rankOne_slack_energy {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (level : ℝ) (u : Fin (n + 1) → ℝ) :
    u ⬝ᵥ ((A - level • onesMatrix n) *ᵥ u) =
      u ⬝ᵥ (A *ᵥ u) - level * (∑ i, u i) ^ 2 := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, onesMatrix_energy]

/-- A positive-semidefinite rank-one slack certifies a normalized energy
lower bound for any real matrix, independently of the moment construction. -/
theorem normalized_lower_bound_of_posSemidef {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (level : ℝ)
    (hA : (A - level • onesMatrix n).PosSemidef)
    (u : Fin (n + 1) → ℝ) (hu : (∑ i, u i) = 1) :
    level ≤ u ⬝ᵥ (A *ᵥ u) := by
  have h : 0 ≤ u ⬝ᵥ ((A - level • onesMatrix n) *ᵥ u) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg u
  rw [rankOne_slack_energy, hu, one_pow, mul_one] at h
  exact sub_nonneg.mp h

/-- The matrix dual slack for a proposed normalized energy lower bound. -/
def dualSlack (n : ℕ) (X level : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  momentMatrix n X - level • onesMatrix n

theorem dualSlack_eq_momentMatrix (n : ℕ) (X level : ℝ) :
    dualSlack n X level = momentMatrix n (X - level) := by
  ext i j
  simp only [dualSlack, momentMatrix, onesMatrix, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  ring

theorem dualSlack_posSemidef_iff (n : ℕ) (X level : ℝ) :
    (dualSlack n X level).PosSemidef ↔ level ≤ X - root n := by
  rw [dualSlack_eq_momentMatrix, momentMatrix_posSemidef_iff]
  constructor <;> intro h <;> linarith

theorem dualSlack_posDef_iff (n : ℕ) (X level : ℝ) :
    (dualSlack n X level).PosDef ↔ level < X - root n := by
  rw [dualSlack_eq_momentMatrix, momentMatrix_posDef_iff]
  constructor <;> intro h <;> linarith

theorem normalized_lower_bound_iff (n : ℕ) (X level : ℝ) :
    (∀ u : Fin (n + 1) → ℝ, (∑ i, u i) = 1 → level ≤ energy X u) ↔
      level ≤ X - root n := by
  constructor
  · intro h
    simpa only [energy_coefficients] using h (coefficients n) (coefficients_sum n)
  · intro h u hu
    exact le_trans h (energy_normalized_minimum X u hu)

/-- Exact primal/dual equivalence, with no supplied analytic enclosure. -/
theorem dual_admission_iff_normalized_lower_bound (n : ℕ) (X level : ℝ) :
    (dualSlack n X level).PosSemidef ↔
      ∀ u : Fin (n + 1) → ℝ, (∑ i, u i) = 1 → level ≤ energy X u := by
  rw [dualSlack_posSemidef_iff, normalized_lower_bound_iff]

theorem optimal_dual_admission (n : ℕ) (X : ℝ) :
    (dualSlack n X (X - root n)).PosSemidef :=
  (dualSlack_posSemidef_iff n X (X - root n)).2 le_rfl

theorem optimal_dual_kernel (n : ℕ) (X : ℝ) :
    (dualSlack n X (X - root n)) *ᵥ coefficients n = 0 := by
  rw [dualSlack_eq_momentMatrix]
  rw [show X - (X - root n) = root n by ring]
  exact momentMatrix_root_mulVec_coefficients n

/-- A strict two-sided error interval is precisely a positive lower slack
and a negative direction at the upper slack. -/
theorem strict_interval_admission_iff (n : ℕ) (X L U : ℝ) :
    (L < X - root n ∧ X - root n < U) ↔
      (momentMatrix n (X - L)).PosDef ∧
        ∃ u : Fin (n + 1) → ℝ, energy (X - U) u < 0 := by
  rw [momentMatrix_posDef_iff, negative_direction_iff]
  constructor <;> rintro ⟨hL, hU⟩ <;> constructor <;> linarith

/-- The upper negative direction can always be the existing canonical vector. -/
theorem strict_interval_canonical_admission_iff (n : ℕ) (X L U : ℝ) :
    (L < X - root n ∧ X - root n < U) ↔
      (momentMatrix n (X - L)).PosDef ∧
        energy (X - U) (coefficients n) < 0 := by
  rw [momentMatrix_posDef_iff, coefficients_energy_neg_iff]
  constructor <;> rintro ⟨hL, hU⟩ <;> constructor <;> linarith

/-- Specialization to the actual zeta value; this is a characterization,
not an assertion that the specified interval has been established. -/
theorem zeta3_dual_interval_iff (n : ℕ) (L U : ℝ) :
    (L < oddZeta 1 - root n ∧ oddZeta 1 - root n < U) ↔
      (momentMatrix n (oddZeta 1 - L)).PosDef ∧
        energy (oddZeta 1 - U) (coefficients n) < 0 :=
  strict_interval_canonical_admission_iff n (oddZeta 1) L U

end AttackOnZeta.Zeta3DualAdmission
