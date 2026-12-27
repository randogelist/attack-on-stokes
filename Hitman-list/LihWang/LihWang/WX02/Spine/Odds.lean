import LihWang.WX02.Spine.Tangent

/-! §43.1. The probability of exactly one success gives the stage gain.
The KL remainder compares x to its normalized odds. -/

noncomputable section
namespace LihWang.WX02

variable {ι : Type*} {s : Finset ι} {x : ι → ℝ}

/-- The reciprocal logarithm bound sums to zero after odds normalization. -/
theorem odds_kl_nonneg {S : ℝ} (hx : ∑ i ∈ s, x i = 1)
    (h₀ : ∀ i ∈ s, 0 ≤ x i) (h₁ : ∀ i ∈ s, x i < 1)
    (hs : ∑ i ∈ s, x i / (1 - x i) = S) (hp : 0 < S) :
    0 ≤ ∑ i ∈ s, x i * Real.log ((1 - x i) * S) := by
  calc
    0 = ∑ i ∈ s, (x i - (x i / (1 - x i)) * S⁻¹) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hx, hs, mul_inv_cancel₀ hp.ne', sub_self]
    _ ≤ _ := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have h : 0 < 1 - x i := sub_pos.mpr (h₁ i hi)
      calc
        x i - (x i / (1 - x i)) * S⁻¹ = x i * (1 - ((1 - x i) * S)⁻¹) := by
          field_simp <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.one_sub_inv_le_log_of_pos (mul_pos h hp)) (h₀ i hi)

/-- A concrete product-times-odds stage bound, with no KL or tangent input. -/
theorem stage_gain_of_odds {r : ℕ} (hr : 2 ≤ r) (hc : s.card = r)
    (hx : ∑ i ∈ s, x i = 1) (h₀ : ∀ i ∈ s, 0 < x i) (h₁ : ∀ i ∈ s, x i < 1) :
    gainCoeff r * (∑ i ∈ s, (x i - 1 / (r : ℝ)) ^ 2) ≤
      Real.log ((∏ i ∈ s, (1 - x i)) * (∑ i ∈ s, x i / (1 - x i))) -
        ((r : ℝ) - 1) * Real.log (1 - 1 / (r : ℝ)) := by
  let S := ∑ i ∈ s, x i / (1 - x i)
  have hr₀ : 0 < r := lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hr
  have hn : s.Nonempty := Finset.card_pos.mp (by rw [hc]; exact hr₀)
  have h : ∀ i ∈ s, 0 < 1 - x i := fun i hi => sub_pos.mpr (h₁ i hi)
  have hp : 0 < S := Finset.sum_pos (fun i hi => div_pos (h₀ i hi) (h i hi)) hn
  have hq : 0 < ∏ i ∈ s, (1 - x i) := Finset.prod_pos h
  have hnn : ∀ i ∈ s, 0 ≤ x i := fun i hi => (h₀ i hi).le
  have hkl := odds_kl_nonneg (S := S) hx hnn h₁ rfl hp
  refine stage_gain_of_phi hr hc hx hnn hkl ?_
  have hcenter : (r : ℝ) * survivalPhi (1 / (r : ℝ)) =
      ((r : ℝ) - 1) * Real.log (1 - 1 / (r : ℝ)) := by
    have hr' : (r : ℝ) ≠ 0 := by positivity
    unfold survivalPhi
    field_simp <;> ring
  have hid : (∑ i ∈ s, survivalPhi (x i)) +
      (∑ i ∈ s, x i * Real.log ((1 - x i) * S)) =
      (∑ i ∈ s, Real.log (1 - x i)) + Real.log S := by
    calc
      _ = ∑ i ∈ s, (Real.log (1 - x i) + x i * Real.log S) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [survivalPhi, Real.log_mul (h i hi).ne' hp.ne']
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hx, one_mul]
  rw [Real.log_mul hq.ne' hp.ne',
    Real.log_prod (s := s) (f := fun i => 1 - x i) (fun i hi => (h i hi).ne'),
    Finset.sum_sub_distrib, Finset.sum_const, hc, nsmul_eq_mul, hcenter, ← hid]
  ring

end LihWang.WX02
end
