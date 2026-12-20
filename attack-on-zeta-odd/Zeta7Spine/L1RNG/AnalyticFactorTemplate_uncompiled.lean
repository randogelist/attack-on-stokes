import Zeta7Spine.L1RNG.MatrixSieve_uncompiled
import Zeta7Spine.L1RNG.RationalProfile_uncompiled
import Zeta7Spine.LeadingCoefficientBridge

/-!
E11. Exact normalization/energy split for the actual seeded pencil.
The two analytic estimates must concern the same MomentFamily and
cofinal set. No uniform energy theorem for the CRT generator is asserted.
Prepared B-Tier source, uncompiled.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Polynomial

namespace Zeta7Spine.L1RNG.AnalyticFactorTemplate

def rawValue (F : MomentFamily) (k : ℕ) : ℝ :=
  (F.raw k).eval₂ (Rat.castHom ℝ) MomentFamily.zetaValue

def leadingMagnitude (F : MomentFamily) (k : ℕ) : ℝ :=
  |((F.raw k).leadingCoeff : ℝ)|

theorem leadingMagnitude_pos (F : MomentFamily) (k : ℕ)
    (hraw : F.RawPositive k) : 0 < leadingMagnitude F k := by
  have hne : F.raw k ≠ 0 := by
    intro hz
    unfold MomentFamily.RawPositive at hraw
    rw [hz] at hraw
    simp at hraw
  have hq := Polynomial.leadingCoeff_ne_zero.mpr hne
  exact abs_pos.mpr (by exact_mod_cast hq)

theorem leadingMagnitude_product (F : MomentFamily) (k : ℕ)
    (hp : AffineMomentDeterminant.PoleHypotheses (F.poles k))
    (hW : ∀ j : Fin (F.dimension k),
      (F.numerator k).eval (LeadingCoefficientBridge.poleNodes (F.poles k) j) ≠ 0) :
    leadingMagnitude F k =
      ∏ j : Fin (F.dimension k), (F.poles k j : ℝ)^6 *
        |(((F.numerator k).eval (LeadingCoefficientBridge.poleNodes (F.poles k) j) : ℚ) : ℝ)| := by
  have h := LeadingCoefficientBridge.momentDeterminant_abs_leadingCoeff_product
    (F.numerator k) (F.poles k) hp hW
  have hr := congrArg (fun q : ℚ => (q : ℝ)) h
  simpa [leadingMagnitude, MomentFamily.raw, Rat.cast_abs, Rat.cast_prod] using hr

theorem log_factor_eq (F : MomentFamily) (k : ℕ)
    (hraw : F.RawPositive k) :
    Real.log (F.analyticFactor k) =
      Real.log (rawValue F k) - Real.log (leadingMagnitude F k) +
        Real.log (F.largeDenominator k : ℝ) := by
  have hr : 0 < rawValue F k := hraw
  have hl := leadingMagnitude_pos F k hraw
  have hD : (0 : ℝ) < (F.largeDenominator k : ℝ) :=
    Nat.cast_pos.mpr (F.large_pos k)
  have hfactor : F.analyticFactor k =
      (rawValue F k / leadingMagnitude F k) * (F.largeDenominator k : ℝ) := by
    change (CanonicalNormalization.positiveNormalize (F.raw k)).eval₂
      (Rat.castHom ℝ) MomentFamily.zetaValue * (F.largeDenominator k : ℝ) = _
    rw [CanonicalNormalization.eval₂_positiveNormalize]
    rfl
  rw [hfactor, Real.log_mul (div_pos hr hl).ne' hD.ne',
    Real.log_div hr.ne' hl.ne']

/-- Rational budget constants: raw log energy E, leading log lower
bound C, and large-prime log upper bound L.
The single finite comparison E-C+L<=-A suffices for the required
arbitrary-slack analytic estimate. -/
def budgetGate (E C₀ L : ℚ) : Bool :=
  decide (E - C₀ + L ≤ -energyThreshold)

theorem budgetGate_iff (E C₀ L : ℚ) :
    budgetGate E C₀ L = true ↔ E - C₀ + L ≤ -energyThreshold := by
  simp [budgetGate]

structure Components (F : MomentFamily) (S : ℕ → Prop) where
  rawRate : ℚ
  leadingRate : ℚ
  largeRate : ℚ
  budget_pass : budgetGate rawRate leadingRate largeRate = true
  raw_positive : ∀ k : ℕ, S k → F.RawPositive k
  /-- All three normalized estimates have the common K^2 scale.
      A separate common k-dependent centering can be absorbed in the
      normalized-energy variant below when the individual rates diverge. -/
  raw_upper : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → S k →
    Real.log (rawValue F k) ≤ ((rawRate : ℝ) + ε) * (k : ℝ)^2
  leading_lower : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → S k →
    ((leadingRate : ℝ) - ε) * (k : ℝ)^2 ≤ Real.log (leadingMagnitude F k)
  large_upper : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → S k →
    Real.log (F.largeDenominator k : ℝ) ≤ ((largeRate : ℝ) + ε) * (k : ℝ)^2

/-- This second form avoids imposing separate finite rates when raw
energy and leading normalization both contain K^2 log K terms. -/
structure NormalizedComponents (F : MomentFamily) (S : ℕ → Prop) where
  normalizedRate : ℚ
  largeRate : ℚ
  budget_pass : budgetGate normalizedRate 0 largeRate = true
  raw_positive : ∀ k : ℕ, S k → F.RawPositive k
  energy_upper : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → S k →
    Real.log (rawValue F k) - Real.log (leadingMagnitude F k) ≤
      ((normalizedRate : ℝ) + ε) * (k : ℝ)^2
  large_upper : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → S k →
    Real.log (F.largeDenominator k : ℝ) ≤ ((largeRate : ℝ) + ε) * (k : ℝ)^2

theorem Components.energy_upper {F : MomentFamily} {S : ℕ → Prop}
    (c : Components F S) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → S k →
      Real.log (rawValue F k) - Real.log (leadingMagnitude F k) ≤
        (((c.rawRate - c.leadingRate : ℚ) : ℝ) + ε) * (k : ℝ)^2 := by
  obtain ⟨N₁, h₁⟩ := c.raw_upper (ε / 2) (half_pos he)
  obtain ⟨N₂, h₂⟩ := c.leading_lower (ε / 2) (half_pos he)
  refine ⟨max N₁ N₂, ?_⟩
  intro k hk hs
  have ha := h₁ k ((le_max_left N₁ N₂).trans hk) hs
  have hb := h₂ k ((le_max_right N₁ N₂).trans hk) hs
  push_cast
  linarith only [ha, hb]

def Components.normalize {F : MomentFamily} {S : ℕ → Prop}
    (c : Components F S) : NormalizedComponents F S where
  normalizedRate := c.rawRate - c.leadingRate
  largeRate := c.largeRate
  budget_pass := by
    apply (budgetGate_iff _ _ _).mpr
    simpa using (budgetGate_iff _ _ _).mp c.budget_pass
  raw_positive := c.raw_positive
  energy_upper := c.energy_upper
  large_upper := c.large_upper

theorem NormalizedComponents.sound {F : MomentFamily} {S : ℕ → Prop}
    (c : NormalizedComponents F S) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → S k →
      Real.log (F.analyticFactor k) ≤
        -((energyThreshold : ℝ) - ε) * (k : ℝ)^2 := by
  obtain ⟨N₁, h₁⟩ := c.energy_upper (ε / 2) (half_pos he)
  obtain ⟨N₂, h₂⟩ := c.large_upper (ε / 2) (half_pos he)
  have hbudgetQ : c.normalizedRate + c.largeRate ≤ -energyThreshold := by
    simpa using (budgetGate_iff _ _ _).mp c.budget_pass
  have hbudget : (c.normalizedRate : ℝ) + (c.largeRate : ℝ) ≤
      -(energyThreshold : ℝ) := by exact_mod_cast hbudgetQ
  refine ⟨max N₁ N₂, ?_⟩
  intro k hk hs
  rw [log_factor_eq F k (c.raw_positive k hs)]
  have ha := h₁ k ((le_max_left N₁ N₂).trans hk) hs
  have hb := h₂ k ((le_max_right N₁ N₂).trans hk) hs
  calc
    _ ≤ ((c.normalizedRate : ℝ) + ε / 2) * (k : ℝ)^2 +
        ((c.largeRate : ℝ) + ε / 2) * (k : ℝ)^2 := add_le_add ha hb
    _ = ((c.normalizedRate : ℝ) + (c.largeRate : ℝ) + ε) * (k : ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hbudget]) (sq_nonneg _)

end Zeta7Spine.L1RNG.AnalyticFactorTemplate
