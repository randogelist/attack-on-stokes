import Spine.TailThreshold
import Spine.HalfFull

/-! Interval indicators on the half-period and the two end intervals
of a prescribed total length. -/

namespace SteklovOdd

open Set MeasureTheory

noncomputable def intervalWeight (a b : ℝ) : ℝ → ℝ :=
  (Ioc a b).indicator (fun _ => 1)

noncomputable def tailWeight (t x : ℝ) : ℝ :=
  intervalWeight 0 (Real.pi * t / 2) x +
    intervalWeight (Real.pi - Real.pi * t / 2) Real.pi x

private theorem intervalWeight_mul_integral {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) (g : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..Real.pi, intervalWeight a b x * g x) = ∫ x in a..b, g x := by
  have hs : Ioc a b ⊆ Ioc (0 : ℝ) Real.pi :=
    fun _ hx => ⟨ha.trans_lt hx.1, hx.2.trans hb⟩
  have he : (fun x => intervalWeight a b x * g x) = (Ioc a b).indicator g := by
    funext x
    by_cases h : x ∈ Ioc a b
    · simp only [intervalWeight, indicator_of_mem h, one_mul]
    · simp only [intervalWeight, indicator_of_notMem h, zero_mul]
  rw [he, intervalIntegral.integral_of_le Real.pi_pos.le, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right hs, intervalIntegral.integral_of_le hab.le]

private theorem intervalWeight_integral {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) :
    (∫ x in (0 : ℝ)..Real.pi, intervalWeight a b x) = b - a := by
  simpa only [mul_one, intervalIntegral.integral_const, smul_eq_mul] using
    intervalWeight_mul_integral ha hab hb (fun _ => 1)

theorem intervalWeight_valid {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) :
    HalfWeight (intervalWeight a b) ((b - a) / Real.pi) := by
  constructor
  · have h : IntervalIntegrable (fun _ => (1 : ℝ)) volume 0 Real.pi :=
      intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le Real.pi_pos.le] at h ⊢
    exact h.indicator measurableSet_Ioc
  · intro x _
    by_cases hx : x ∈ Ioc a b
    · rw [intervalWeight, indicator_of_mem hx]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [intervalWeight, indicator_of_notMem hx]
      exact ⟨le_rfl, zero_le_one⟩
  · rw [intervalWeight_integral ha hab hb, mul_div_cancel₀ _ Real.pi_pos.ne']

theorem intervalWeight_mass {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi)
    (f : ℝ → ℝ) :
    halfMass (intervalWeight a b) f = ∫ x in a..b, f x ^ 2 :=
  intervalWeight_mul_integral ha hab hb (fun x => f x ^ 2)

private theorem tail_locations {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < Real.pi * t / 2 ∧ Real.pi * t / 2 ≤ Real.pi - Real.pi * t / 2 ∧
      Real.pi - Real.pi * t / 2 < Real.pi := by
  have hp := half_pos (mul_pos Real.pi_pos ht.1)
  exact ⟨hp, by linarith only [mul_le_mul_of_nonneg_left ht.2.le Real.pi_pos.le],
    sub_lt_self _ hp⟩

theorem tailWeight_valid {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HalfWeight (tailWeight t) t := by
  obtain ⟨hl, hm, hr⟩ := tail_locations ht
  have h₁ := intervalWeight_valid le_rfl hl (hm.trans hr.le)
  have h₂ := intervalWeight_valid (hl.le.trans hm) hr le_rfl
  refine ⟨h₁.integrable.add h₂.integrable, ?_, ?_⟩
  · intro x hx
    rcases le_or_gt x (Real.pi * t / 2) with h | h
    · have hnot : x ∉ Ioc (Real.pi - Real.pi * t / 2) Real.pi :=
        fun h' => (not_lt_of_ge (h.trans hm)) h'.1
      have hz : intervalWeight (Real.pi - Real.pi * t / 2) Real.pi x = 0 := by
        simp only [intervalWeight, indicator_of_notMem hnot]
      rw [tailWeight, hz, add_zero]
      exact h₁.bounds x hx
    · have hnot : x ∉ Ioc (0 : ℝ) (Real.pi * t / 2) := fun h' => (not_le_of_gt h) h'.2
      have hz : intervalWeight 0 (Real.pi * t / 2) x = 0 := by
        simp only [intervalWeight, indicator_of_notMem hnot]
      rw [tailWeight, hz, zero_add]
      exact h₂.bounds x hx
  · unfold tailWeight
    rw [intervalIntegral.integral_add h₁.integrable h₂.integrable,
      intervalWeight_integral le_rfl hl (hm.trans hr.le),
      intervalWeight_integral (hl.le.trans hm) hr le_rfl]
    ring

theorem tailWeight_mass {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {f : ℝ → ℝ} (hf : Continuous f) :
    halfMass (tailWeight t) f = tailMass t f := by
  obtain ⟨hl, hm, hr⟩ := tail_locations ht
  have h₁ := intervalWeight_valid le_rfl hl (hm.trans hr.le)
  have h₂ := intervalWeight_valid (hl.le.trans hm) hr le_rfl
  simp only [halfMass, tailWeight, add_mul]
  rw [intervalIntegral.integral_add (h₁.sq_int hf) (h₂.sq_int hf), tailMass]
  exact congrArg₂ (· + ·) (intervalWeight_mass le_rfl hl (hm.trans hr.le) f)
    (intervalWeight_mass (hl.le.trans hm) hr le_rfl f)

end SteklovOdd
