import RHRed.GIGAGP_E01.Spine.Index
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

section
open Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm
variable {P} (D : Data P)

lemma Data.gp_short_forms : ∃ q > (0 : ℚ), ∃ B, B = (q : ℂ) • D.projectedPoincare ∧ (∃ S ⊆
  D.integralRamified, span ℂ S = ⊤ ∧ ∀ φ ∈ S, ∀ s σ, (D.Θ 1 (B s φ)).normSqAt σ ≤ exp (D.mainHeight
  - D.m * D.remainder + D.logB * D.budget)) ∧ ∀ (t : Finset D.G) n (y : Fin n → _), (∀ i, y i ∈
  Set.image2 (B ·) t D.integralRamified) → D.GPIndexLe y (#t) (#t * finrank ℂ D.Column * D.budget) := by
  obtain ⟨q, hq, B, hB, ⟨U, hU, hsp, h⟩, hI⟩ := D.gp_short_forms_tight
  exact ⟨q, hq, B, hB, ⟨U, hU, hsp, fun φ hφ s σ =>
    (h φ hφ s σ).trans (exp_le_exp.mpr (add_le_add le_rfl D.gp_short_cost_le))⟩, hI⟩
end

section
open Finset LinearMap Real Submodule LevelPlaces.LevelForm
lemma Data.gp_family {P} (D : Data P) : ∃ n, ∃ y : Fin n → _, LinearIndependent ℂ y ∧
    (1 - 4 / D.b ^ 2) * D.rowDim ≤ n ∧
  (∃ nt, ∃ δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget, D.GPIndexLe y nt δ) ∧ ∀ σ,
  covolumeSq (D.Θ 1 ∘ y) σ ≤ exp (n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget)) := by
  obtain ⟨n, y, i, hn, hI, h⟩ := D.gp_family_tight
  exact ⟨n, y, i, hn, hI, fun σ => (h σ).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl D.gp_short_cost_le) (Nat.cast_nonneg n)))⟩
end

namespace GPArithmetic
open Finset Real LinearMap Submodule LevelPlaces.LevelForm
noncomputable section

variable {Q : Parameters} (D : Data Q)

lemma gpPplus_ne : gpPplus D ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ ?_
  exact_mod_cast (mem_filter.mp hp).2.ne_zero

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

theorem gp_rows_from_joint (D : Data Q) :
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
