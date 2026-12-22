import RHRed.GIGAGP_E01.Spine.Arithmetic

/-!
Optional equivalence at fixed rows and fixed scalar. This proof imports
neither construction of the scalar. Only the six remaining existential
witnesses are projected away. The cap can itself serve as the cost bound.
-/

set_option autoImplicit false

namespace GPArithmetic
open Finset IntermediateField Module Real AdjoinSimple
noncomputable section

variable {Q : Parameters} (D : Data Q)

theorem gp_fixed_iff {l nt : ℕ} (y : Fin l → D.rows) (W : ℂ) :
    (LinearIndependent ℂ y ∧ (1 - 4 / D.b ^ 2) * D.rowDim ≤ l ∧
      D.GPIndexLe y nt (5 * D.rowDim * log (1 + D.b ^ 2) * D.budget) ∧ W ≠ 0 ∧
      (∀ τ : ℂ ≃+* ℂ, ‖τ W‖ ≤ ‖τ (gpPplus D)‖ *
        exp (l * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) +
          D.rowDim * D.b + D.m * D.gpLiftArch)) ∧
      (∀ ι : PrimePadicIso, ‖ι.2 W‖ ≤ exp (gpTableCost D nt ι.1.val))) ↔
    ∃ (δ : ℝ) (s : Finset (ℚ⟮W⟯ →ₐ[ℚ] ℂ)) (σ : (ℚ⟮W⟯ →ₐ[ℚ] ℂ) → ℂ ≃+* ℂ)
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
  constructor
  · rintro ⟨hi, hl, hI, hw, ha, hf⟩
    have hA : IsAlgebraic ℚ W := isAlgebraic_of_padic (by simpa using hf ⟨default, ·⟩)
    obtain ⟨s, σ, a, b, hall, hσ, hr, hs, hb, hc, hq⟩ := gp_reduced_norm W hA
    obtain ⟨κ, hκ, hT⟩ := gp_table_exists s.card (gpTableCost D nt) (gp_rows_bound D hI)
    exact ⟨5 * D.rowDim * log (1 + D.b ^ 2) * D.budget, s, σ, a, b, κ, hi, hl, le_rfl, hI, hw, hA, ha, hf, hall, hσ, hr, hs, hb, hc,
      hq, hκ, hT, gp_exact s σ (gpTableCost D nt) hb hκ hc hq hf (fun p hp => (hT p hp).ge)⟩
  · rintro ⟨δ, s, σ, a, b, κ, hi, hl, hδ, hI, hw, _, ha, hf, _⟩
    exact ⟨hi, hl, ⟨fun U => (hI.1 U).trans hδ, hI.2⟩, hw, ha, hf⟩

end
end GPArithmetic
