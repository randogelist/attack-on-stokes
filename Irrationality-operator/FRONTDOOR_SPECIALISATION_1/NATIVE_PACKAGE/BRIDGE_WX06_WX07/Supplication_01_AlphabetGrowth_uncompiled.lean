import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE_uncompiled
import Frontdoor.EventualClippingEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! WX06 supplication_01: actual FRONTDOOR alphabet growth.
Prepared proof body; native verification pending. -/

noncomputable section
namespace NumberTheory.FrontdoorSpecialisation1
open NumberTheory.Frontdoor

/-- The actual interior alphabets eventually dominate every fixed natural.
Uses the stronger native ratio inequality q² ≤ 2r and the positive gap
2 - exponent s. No asymptotic or prime-distribution axiom is supplied. -/
theorem wx06_alphabet_growth
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (ht : s < 1)
    (m : ℕ) : ∃ n : ℕ, ∀ j ≥ n, m ≤ alphabet b s j := by
  obtain ⟨N₁, h₁⟩ := eventual_interior_clipping b hb s hs ht
  obtain ⟨N₂, h₂⟩ := eventual_shifted_square_le_denom_rpow
    b hb (2 - exponent s) (sub_pos.mpr (exponent_lt_two s hs))
  refine ⟨max N₁ (max N₂ (4 * m)), ?_⟩
  intro j hj
  have hj₁ : N₁ ≤ j := (le_max_left _ _).trans hj
  have hj₂ : N₂ ≤ j := (le_max_left _ _).trans ((le_max_right _ _).trans hj)
  have hjm : 4 * m ≤ j := (le_max_right _ _).trans ((le_max_right _ _).trans hj)
  have hjmR : 4 * (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjm
  have hq : (0 : ℝ) < (denom b j : ℝ) := denom_cast_positive b j
  have hpow : 4 * (m : ℝ) ≤ (denom b j : ℝ) ^ (2 - exponent s) := by
    apply le_trans _ (h₂ j hj₂)
    nlinarith [Nat.cast_nonneg j, hjmR]
  have hprod := mul_le_mul_of_nonneg_left hpow
    (Real.rpow_nonneg hq.le (exponent s))
  have hidentity :
      (denom b j : ℝ) ^ exponent s *
        (denom b j : ℝ) ^ (2 - exponent s) = (denom b j : ℝ)^2 := by
    rw [← Real.rpow_add hq]
    have he : exponent s + (2 - exponent s) = 2 := by ring
    rw [he, Real.rpow_two]
  rw [hidentity] at hprod
  have hw := (weight_rpow_mul_bounds_of_clipping b s j
    (exponent_nonneg s hs.le ht.le) (h₁ j hj₁).1 (h₁ j hj₁).2).2
  have hmw := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hr : (denom b j : ℝ)^2 ≤ 2 * (ratio b j : ℝ) := by
    exact_mod_cast denom_sq_le_twice_ratio b hb j
  have hfinal : (m : ℝ) * (weight b s j : ℝ) ≤ (ratio b j : ℝ) := by
    nlinarith only [hmw, hprod, hr]
  unfold alphabet
  apply (Nat.le_div_iff_mul_le (weight_pos_of_cutoff b s j (cubic_cutoff b hb j))).2
  exact_mod_cast hfinal

end NumberTheory.FrontdoorSpecialisation1
