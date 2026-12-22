import RHRed.GIGAGP_E01.Spine.Rows
import RHRed.GIGAGP_E01.Spine.Arithmetic

/-!
GIGA_GP E01 · main
Adapted from the New/ sources in the compact GRH proof by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. Licensed under Apache 2.0.
Source revision 3038dd369aadc77de952249f68bc0b729c222e5c, attack-on-stokes.
The E01 variants keep pointwise bounds and a common comparison scalar.
-/

set_option autoImplicit true

namespace GPArithmetic
open Finset IntermediateField Module Real AdjoinSimple
noncomputable section

variable {Q : Parameters} (D : Data Q)

/-- Assemble the comparison and its reduced field norm. The declared table
has no separate allowance for the auxiliary inverse factors. -/
theorem gp_certificate :
    ∃ (l nt : ℕ) (y : Fin l → D.rows) (δ : ℝ) (W : ℂ)
      (s : Finset (ℚ⟮W⟯ →ₐ[ℚ] ℂ)) (σ : (ℚ⟮W⟯ →ₐ[ℚ] ℂ) → ℂ ≃+* ℂ)
      (a : ℤ) (b : ℕ) (κ : ℕ →₀ ℕ),
      LinearIndependent ℂ y ∧ (1 - 4 / D.b ^ 2) * D.rowDim ≤ l ∧
      δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget ∧ D.GPIndexLe y nt δ ∧
      W ≠ 0 ∧ IsAlgebraic ℚ W ∧
      (∀ τ : ℂ ≃+* ℂ, ‖τ W‖ ≤ ‖τ (gpPplus D)‖ *
        exp (l * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) +
          D.rowDim * D.b + D.m * D.gpLiftArch)) ∧
      (∀ ι : PrimePadicIso, ‖ι.2 W‖ ≤ exp (gpTableCost D nt ι.1.val)) ∧
      (∀ j, j ∈ s) ∧ (∀ j, σ j W = j (gen ℚ W)) ∧
      s.card = finrank ℚ ℚ⟮W⟯ ∧ 0 < s.card ∧ b ≠ 0 ∧ Nat.Coprime a.natAbs b ∧
      (∏ j ∈ s, σ j W) * (b : ℂ) = (a : ℂ) ∧
      (∀ p ∈ κ.support, Nat.Prime p) ∧
      (∀ p : ℕ, p.Prime → κ p = ⌊(s.card : ℝ) * gpTableCost D nt p / log p⌋₊) ∧
      GIGA_GP b κ := by
  obtain ⟨l, nt, y, δ, W, hi, hl, hδ, hI, hw, hA, ha, hf⟩ := gp_rows D
  obtain ⟨s, σ, a, b, hall, hσ, hr, hs, hb, hc, hq⟩ := gp_reduced_norm W hA
  obtain ⟨κ, hκ, hT⟩ := gp_table_exists s.card (gpTableCost D nt) (gp_rows_bound D hI)
  exact ⟨l, nt, y, δ, W, s, σ, a, b, κ, hi, hl, hδ, hI, hw, hA, ha, hf, hall, hσ, hr, hs, hb, hc,
    hq, hκ, hT, gp_exact s σ (gpTableCost D nt) hb hκ hc hq hf (fun p hp => (hT p hp).ge)⟩

end
end GPArithmetic
