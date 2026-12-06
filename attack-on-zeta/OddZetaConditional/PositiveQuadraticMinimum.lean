import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# A normalized minimum for a finite positive definite quadratic form

For a real positive definite matrix H and a nonzero vector u, the minimum
of a dot (H mulVec a) subject to u dot a = 1 is the reciprocal of
u dot (H inverse mulVec u). The minimizer is written explicitly. The lower
bound follows by completing the square around that vector.

No research axiom or unresolved provider is declared in this module.
PREPARED_SOURCE: matching assigned native work evidence is recorded separately.
-/

set_option autoImplicit false

noncomputable section

open Matrix

namespace AttackOnZeta.PositiveQuadraticMinimum

variable {n : Type*} [Fintype n] [DecidableEq n]

def inverseMass (H : Matrix n n ℝ) (u : n → ℝ) : ℝ :=
  u ⬝ᵥ (H⁻¹ *ᵥ u)

def minimizer (H : Matrix n n ℝ) (u : n → ℝ) : n → ℝ :=
  (inverseMass H u)⁻¹ • (H⁻¹ *ᵥ u)

theorem inverseMass_pos {H : Matrix n n ℝ} (hH : H.PosDef)
    {u : n → ℝ} (hu : u ≠ 0) : 0 < inverseMass H u := by
  simpa [inverseMass] using hH.inv.dotProduct_mulVec_pos hu

theorem quadratic_nonneg {H : Matrix n n ℝ} (hH : H.PosDef) (a : n → ℝ) :
    0 ≤ a ⬝ᵥ (H *ᵥ a) := by
  simpa using hH.posSemidef.dotProduct_mulVec_nonneg a

/-- Real Hermitian symmetry gives symmetry of the associated bilinear form. -/
theorem bilinear_symm {H : Matrix n n ℝ} (hH : H.PosDef) (a b : n → ℝ) :
    a ⬝ᵥ (H *ᵥ b) = b ⬝ᵥ (H *ᵥ a) := by
  have htrans : Hᵀ = H := by
    ext i j
    simpa using hH.isHermitian.apply i j
  simpa only [htrans] using Matrix.dotProduct_transpose_mulVec H a b

theorem mulVec_inverse {H : Matrix n n ℝ} (hH : H.PosDef) (u : n → ℝ) :
    H *ᵥ (H⁻¹ *ᵥ u) = u := by
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit),
    Matrix.one_mulVec]

theorem minimizer_normalized {H : Matrix n n ℝ} (hH : H.PosDef)
    {u : n → ℝ} (hu : u ≠ 0) : u ⬝ᵥ minimizer H u = 1 := by
  unfold minimizer
  rw [dotProduct_smul]
  change (inverseMass H u)⁻¹ * inverseMass H u = 1
  exact inv_mul_cancel₀ (inverseMass_pos hH hu).ne'

theorem mulVec_minimizer {H : Matrix n n ℝ} (hH : H.PosDef) (u : n → ℝ) :
    H *ᵥ minimizer H u = (inverseMass H u)⁻¹ • u := by
  unfold minimizer
  rw [Matrix.mulVec_smul, mulVec_inverse hH u]

theorem minimizer_energy {H : Matrix n n ℝ} (hH : H.PosDef)
    {u : n → ℝ} (hu : u ≠ 0) :
    minimizer H u ⬝ᵥ (H *ᵥ minimizer H u) = 1 / inverseMass H u := by
  have hnorm : minimizer H u ⬝ᵥ u = 1 :=
    (dotProduct_comm (minimizer H u) u).trans (minimizer_normalized hH hu)
  rw [mulVec_minimizer hH u, dotProduct_smul, hnorm]
  simp only [smul_eq_mul, mul_one, one_div]

theorem normalized_cross {H : Matrix n n ℝ} (hH : H.PosDef)
    (u a : n → ℝ) (ha : u ⬝ᵥ a = 1) :
    a ⬝ᵥ (H *ᵥ minimizer H u) = 1 / inverseMass H u := by
  have hnorm : a ⬝ᵥ u = 1 := (dotProduct_comm a u).trans ha
  rw [mulVec_minimizer hH u, dotProduct_smul, hnorm]
  simp only [smul_eq_mul, mul_one, one_div]

/-- Completing the square gives the exact normalized minimum lower bound. -/
theorem normalized_minimum_lower {H : Matrix n n ℝ} (hH : H.PosDef)
    {u : n → ℝ} (hu : u ≠ 0) (a : n → ℝ) (ha : u ⬝ᵥ a = 1) :
    1 / inverseMass H u ≤ a ⬝ᵥ (H *ᵥ a) := by
  have hnonneg := quadratic_nonneg hH (a - minimizer H u)
  have hexpand :
      (a - minimizer H u) ⬝ᵥ (H *ᵥ (a - minimizer H u)) =
        a ⬝ᵥ (H *ᵥ a) - a ⬝ᵥ (H *ᵥ minimizer H u) -
          minimizer H u ⬝ᵥ (H *ᵥ a) +
            minimizer H u ⬝ᵥ (H *ᵥ minimizer H u) := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
    ring
  have hcross := normalized_cross hH u a ha
  have hcross' : minimizer H u ⬝ᵥ (H *ᵥ a) = 1 / inverseMass H u :=
    (bilinear_symm hH (minimizer H u) a).trans hcross
  rw [hexpand, hcross, hcross', minimizer_energy hH hu] at hnonneg
  linarith only [hnonneg]

/-- The explicit inverse vector attains the normalized quadratic minimum. -/
theorem normalized_minimum_attained {H : Matrix n n ℝ} (hH : H.PosDef)
    {u : n → ℝ} (hu : u ≠ 0) :
    ∃ a : n → ℝ, u ⬝ᵥ a = 1 ∧
      a ⬝ᵥ (H *ᵥ a) = 1 / inverseMass H u :=
  ⟨minimizer H u, minimizer_normalized hH hu, minimizer_energy hH hu⟩

end AttackOnZeta.PositiveQuadraticMinimum

end
