import RHRed.GIGAGP_E01.Spine.Budget
import RHRed.GIGAGP_E01.Spine.Direct
import RHRed.GIGAGP_E01.Spine.Inverse
import RHRed.GIGAGP_E01.Spine.Selection

/-!
GIGA_GP E01 · Rows
Adapted from the New/ sources in the compact GRH proof by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. Licensed under Apache 2.0.
Source revision 3038dd369aadc77de952249f68bc0b729c222e5c, attack-on-stokes.
The E01 variants keep pointwise bounds and a common comparison scalar.
-/

set_option autoImplicit true

namespace GPArithmetic
open Finset Real LinearMap Submodule LevelPlaces.LevelForm
noncomputable section

variable {Q : Parameters} (D : Data Q)

/-- The two inequalities hold for one scalar. In particular, its choice does
not depend on the embedding, the denominator, the table or the deficient primes. -/
theorem gp_joint {l nt : ℕ} {y : Fin l → D.rows} {δ V : ℝ}
    (i : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.rowDim ≤ l)
    (I : D.GPIndexLe y nt δ) (hV : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V)
    {θ} (o : D.GPFit θ) :
    ∃ W : ℂ, W ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ W‖ ≤ ‖σ (gpPplus D)‖ *
        exp (V + D.rowDim * D.b + D.m * D.gpLiftArch)) ∧
      ∀ ι : PrimePadicIso, ‖ι.2 W‖ ≤ exp (gpTableCost D nt ι.1.val) := by
  obtain ⟨_, _, hZ⟩ := D.gp_volume
  obtain ⟨w, hw, harch, hfin⟩ := (Data.gp_direct i hn I hV o).mul (Data.gp_inverse o)
  refine ⟨gpPplus D * w, mul_ne_zero (gpPplus_ne D) hw, fun σ => ?_, fun ι => ?_⟩
  · rw [map_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (harch σ) (norm_nonneg _)
  · have hf := hfin ι
    have hz : (D.𝔷 (θ ι) / D.𝔷 1) * (D.𝔷 1 / D.𝔷 (θ ι)) = 1 := by
      field_simp [(hZ (θ ι)).1, (hZ 1).1]
    simp only [Pi.mul_apply, Pi.add_apply, hz, mul_one] at hf
    rw [map_mul, norm_mul]
    refine (mul_le_mul (gp_forced D ι) hf (norm_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp, add_comm, ← sub_eq_add_neg]
    exact gp_absorb D nt _

theorem gp_rows (D : Data Q) :
    ∃ (l nt : ℕ) (y : Fin l → D.rows) (δ : ℝ) (W : ℂ),
      LinearIndependent ℂ y ∧ (1 - 4 / D.b ^ 2) * D.rowDim ≤ l ∧
      δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget ∧ D.GPIndexLe y nt δ ∧
      W ≠ 0 ∧ IsAlgebraic ℚ W ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ W‖ ≤ ‖σ (gpPplus D)‖ *
        exp (l * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) +
          D.rowDim * D.b + D.m * D.gpLiftArch)) ∧
      ∀ ι : PrimePadicIso, ‖ι.2 W‖ ≤ exp (gpTableCost D nt ι.1.val) := by
  obtain ⟨θ, o⟩ := D.exists_gpFit
  obtain ⟨l, y, i, hn, ⟨nt, δ, hδ, I⟩, hV⟩ := D.gp_family
  obtain ⟨W, hW, ha, hf⟩ := gp_joint D i hn I hV o
  have alg : IsAlgebraic ℚ W := isAlgebraic_of_padic (by simpa using hf ⟨default, ·⟩)
  exact ⟨l, nt, y, δ, W, i, hn, hδ, I, hW, alg, ha, hf⟩

end
end GPArithmetic
