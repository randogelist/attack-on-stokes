import OddZetaConditional.Zeta3DualAdmission
import OddZetaConditional.Zeta3MomentSeries

/-!
# Finite beta-kernel completion and the exact normalized minimum

A concrete vector whose coefficients sum to one and whose beta-matrix
product is the constant vector L determines the minimum exactly. The
proof expands the quadratic form about that vector and uses the already
proved strict positivity of the finite beta matrix.

The normalization and kernel equations are explicit inputs for a separate
rational coefficient construction. No minimum, zeta error enclosure,
arithmetic cofinality, or irrationality assertion is assumed here.

PREPARED_SOURCE: static preparation only; no native result is claimed for
this new module.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3BetaMinimum

open Zeta3CauchyComparison Zeta3DualAdmission Zeta3MomentSeries
open scoped BigOperators Matrix

/-- Symmetry of the explicit finite beta kernel. -/
theorem betaMatrix_transpose (m : ℕ) :
    (betaMatrix m)ᵀ = betaMatrix m := by
  ext i j
  simp only [Matrix.transpose_apply, betaMatrix_apply]
  simp only [add_comm (j.val : ℝ) (i.val : ℝ)]

/-- The kernel equation reads off the energy of the normalized vector. -/
theorem beta_energy_eq (n : ℕ) (L : ℝ) (d : Fin (n + 1) → ℝ)
    (hd : (∑ i, d i) = 1)
    (hBd : (betaMatrix (n + 1)) *ᵥ d = fun _ => L) :
    quadratic (betaMatrix (n + 1)) d = L := by
  unfold quadratic
  rw [hBd]
  change (∑ i, d i * L) = L
  rw [← Finset.sum_mul, hd, one_mul]

private theorem beta_dotProduct_mulVec_comm {n : ℕ}
    (u v : Fin (n + 1) → ℝ) :
    u ⬝ᵥ ((betaMatrix (n + 1)) *ᵥ v) =
      v ⬝ᵥ ((betaMatrix (n + 1)) *ᵥ u) := by
  have h := Matrix.dotProduct_transpose_mulVec (betaMatrix (n + 1)) u v
  rwa [betaMatrix_transpose] at h

private theorem beta_dotProduct_mulVec_kernel {n : ℕ} (L : ℝ)
    (d : Fin (n + 1) → ℝ)
    (hBd : (betaMatrix (n + 1)) *ᵥ d = fun _ => L)
    (u : Fin (n + 1) → ℝ) :
    u ⬝ᵥ ((betaMatrix (n + 1)) *ᵥ d) = L * (∑ i, u i) := by
  rw [hBd]
  change (∑ i, u i * L) = L * (∑ i, u i)
  rw [← Finset.sum_mul, mul_comm]

/-- The full quadratic expansion before choosing the normalizing scalar. -/
theorem beta_energy_sub_smul (n : ℕ) (L : ℝ) (d : Fin (n + 1) → ℝ)
    (hd : (∑ i, d i) = 1)
    (hBd : (betaMatrix (n + 1)) *ᵥ d = fun _ => L)
    (a : ℝ) (u : Fin (n + 1) → ℝ) :
    quadratic (betaMatrix (n + 1)) (u - a • d) =
      quadratic (betaMatrix (n + 1)) u - 2 * a * L * (∑ i, u i) +
        a ^ 2 * L := by
  have hud := beta_dotProduct_mulVec_kernel L d hBd u
  have hdu : d ⬝ᵥ ((betaMatrix (n + 1)) *ᵥ u) = L * (∑ i, u i) := by
    rw [beta_dotProduct_mulVec_comm]
    exact hud
  have hdd := beta_energy_eq n L d hd hBd
  change d ⬝ᵥ ((betaMatrix (n + 1)) *ᵥ d) = L at hdd
  simp only [quadratic, Matrix.mulVec_sub, Matrix.mulVec_smul,
    sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  rw [hud, hdu, hdd]
  ring

/-- Centering by the coefficient sum gives an exact nonnegative remainder. -/
theorem beta_energy_completion (n : ℕ) (L : ℝ) (d : Fin (n + 1) → ℝ)
    (hd : (∑ i, d i) = 1)
    (hBd : (betaMatrix (n + 1)) *ᵥ d = fun _ => L)
    (u : Fin (n + 1) → ℝ) :
    quadratic (betaMatrix (n + 1)) u = L * (∑ i, u i) ^ 2 +
      quadratic (betaMatrix (n + 1)) (u - (∑ i, u i) • d) := by
  rw [beta_energy_sub_smul n L d hd hBd]
  ring

/-- On the normalization hyperplane the centered vector is exactly u-d. -/
theorem beta_normalized_completion (n : ℕ) (L : ℝ)
    (d : Fin (n + 1) → ℝ) (hd : (∑ i, d i) = 1)
    (hBd : (betaMatrix (n + 1)) *ᵥ d = fun _ => L)
    (u : Fin (n + 1) → ℝ) (hu : (∑ i, u i) = 1) :
    quadratic (betaMatrix (n + 1)) u = L +
      quadratic (betaMatrix (n + 1)) (u - d) := by
  simpa only [hu, one_smul, one_pow, mul_one] using
    beta_energy_completion n L d hd hBd u

private theorem beta_slack_isHermitian (n : ℕ) (L : ℝ) :
    (betaMatrix (n + 1) - L • onesMatrix n).IsHermitian := by
  change (betaMatrix (n + 1) - L • onesMatrix n)ᴴ =
    betaMatrix (n + 1) - L • onesMatrix n
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
    onesMatrix, Matrix.of_apply, smul_eq_mul, mul_one, star_trivial,
    betaMatrix_apply]
  simp only [add_comm (j.val : ℝ) (i.val : ℝ)]

/-- The normalized kernel vector supplies the actual finite dual certificate.
Positivity is proved by completion, without a supplied minimum premise. -/
theorem beta_dual_slack_posSemidef (n : ℕ) (L : ℝ)
    (d : Fin (n + 1) → ℝ) (hd : (∑ i, d i) = 1)
    (hBd : (betaMatrix (n + 1)) *ᵥ d = fun _ => L) :
    (betaMatrix (n + 1) - L • onesMatrix n).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (beta_slack_isHermitian n L)
  intro u
  have hrem := quadratic_nonneg (betaMatrix_posDef (n + 1)).posSemidef
    (u - (∑ i, u i) • d)
  have hcompletion := beta_energy_completion n L d hd hBd u
  have h : 0 ≤ u ⬝ᵥ ((betaMatrix (n + 1) - L • onesMatrix n) *ᵥ u) := by
    rw [rankOne_slack_energy]
    change 0 ≤ quadratic (betaMatrix (n + 1)) u - L * (∑ i, u i) ^ 2
    linarith only [hrem, hcompletion]
  simpa only [star_trivial] using h

/-- Every normalized real coefficient vector has beta energy at least L. -/
theorem beta_normalized_minimum (n : ℕ) (L : ℝ)
    (d : Fin (n + 1) → ℝ) (hd : (∑ i, d i) = 1)
    (hBd : (betaMatrix (n + 1)) *ᵥ d = fun _ => L)
    (u : Fin (n + 1) → ℝ) (hu : (∑ i, u i) = 1) :
    L ≤ quadratic (betaMatrix (n + 1)) u := by
  simpa only [quadratic] using
    normalized_lower_bound_of_posSemidef (betaMatrix (n + 1)) L
      (beta_dual_slack_posSemidef n L d hd hBd) u hu

/-- Strict beta positivity makes the normalized minimizer unique. -/
theorem beta_normalized_energy_eq_iff (n : ℕ) (L : ℝ)
    (d : Fin (n + 1) → ℝ) (hd : (∑ i, d i) = 1)
    (hBd : (betaMatrix (n + 1)) *ᵥ d = fun _ => L)
    (u : Fin (n + 1) → ℝ) (hu : (∑ i, u i) = 1) :
    quadratic (betaMatrix (n + 1)) u = L ↔ u = d := by
  constructor
  · intro he
    by_contra hud
    have hdiff : u - d ≠ 0 := by
      intro hz
      exact hud (sub_eq_zero.mp hz)
    have hpos := quadratic_pos (betaMatrix_posDef (n + 1)) (u - d) hdiff
    have hcompletion := beta_normalized_completion n L d hd hBd u hu
    linarith only [he, hpos, hcompletion]
  · intro he
    rw [he]
    exact beta_energy_eq n L d hd hBd

/-- Normalization rules out the zero vector, so the exact level is positive. -/
theorem beta_level_pos (n : ℕ) (L : ℝ) (d : Fin (n + 1) → ℝ)
    (hd : (∑ i, d i) = 1)
    (hBd : (betaMatrix (n + 1)) *ᵥ d = fun _ => L) : 0 < L := by
  have hd0 : d ≠ 0 := by
    intro he
    simp [he] at hd
  rw [← beta_energy_eq n L d hd hBd]
  exact quadratic_pos (betaMatrix_posDef (n + 1)) d hd0

end AttackOnZeta.Zeta3BetaMinimum
