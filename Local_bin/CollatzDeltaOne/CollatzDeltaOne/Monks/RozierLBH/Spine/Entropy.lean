import CollatzDeltaOne.Monks.RozierLBH.Spine.Orbit

/-! The loss of binary entropy on the interval [4/7,1]. -/
namespace CollatzDeltaOne.Monks.RozierLBH

open CollatzAP
set_option autoImplicit false

theorem gap_pos : 0 < gap := by
  unfold gap
  exact sub_pos.mpr (Real.binEntropy_lt_log_two.mpr (by norm_num))

/-- The factor log 2 converts the power written in bits to natural logs. -/
theorem log_bound {C : ℝ} {n j : ℕ} (hj : 0 < j) (hb : Bound C n j) :
    (Real.log 2 - Real.binEntropy (ratio n j)) * (j : ℝ) ≤
      Real.log (n : ℝ) + C * Real.log (j : ℝ) := by
  have hjr : 0 < (j : ℝ) := by exact_mod_cast hj
  have ht : (0 : ℝ) < 2 := by norm_num
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Bound entropyBits at hb
  have ha := Real.rpow_pos_of_pos hjr (-C)
  have hz := Real.rpow_pos_of_pos ht
    ((j : ℝ) * (1 - Real.binEntropy (ratio n j) / Real.log 2))
  have hm := Real.log_le_log (mul_pos ha hz) hb
  rw [Real.log_mul ha.ne' hz.ne', Real.log_rpow hjr, Real.log_rpow ht,
    mul_assoc (j : ℝ), sub_mul, one_mul, div_mul_cancel₀ _ hl.ne'] at hm
  calc
    _ = -C * Real.log (j : ℝ) +
        (j : ℝ) * (Real.log 2 - Real.binEntropy (ratio n j)) +
        C * Real.log (j : ℝ) := by ring
    _ ≤ _ := add_le_add hm le_rfl

theorem entropy_ceiling {n j : ℕ} (hj : 0 < j) (hq : 4*j ≤ 7 * oddSteps j n) :
    Real.binEntropy (ratio n j) ≤ Real.binEntropy (4 / 7) := by
  have hp : (0 : ℝ) < j := by exact_mod_cast hj
  have hq' : 4 * (j : ℝ) ≤ 7 * (oddSteps j n : ℝ) := by exact_mod_cast hq
  have hlo : (4 : ℝ) / 7 ≤ ratio n j := by
    unfold ratio
    apply (le_div_iff₀ hp).mpr
    linarith only [hq']
  have hhi : ratio n j ≤ 1 := by
    unfold ratio
    apply (div_le_iff₀ hp).mpr
    rw [one_mul]
    exact_mod_cast count_le j n
  have ha : (4 : ℝ) / 7 ∈ Set.Icc (2⁻¹ : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hb : ratio n j ∈ Set.Icc (2⁻¹ : ℝ) 1 := ⟨ha.1.trans hlo, hhi⟩
  exact Real.binEntropy_strictAntiOn.antitoneOn ha hb hlo

/-- At any length with no strict drop, one LBH instance caps a linear function. -/
theorem cost_of_no_drop {C : ℝ} {n j : ℕ} (hn : 1 < n) (hj : 0 < j)
    (hb : Bound C n j) (h : ∀ i : ℕ, i ≤ j → n ≤ orbit i n) :
    gap * (j : ℝ) ≤ Real.log (n : ℝ) + C * Real.log (j : ℝ) := by
  have he := entropy_ceiling hj (count_floor hn h)
  have hc : gap ≤ Real.log 2 - Real.binEntropy (ratio n j) :=
    sub_le_sub_left he _
  exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg j)).trans (log_bound hj hb)

end CollatzDeltaOne.Monks.RozierLBH
