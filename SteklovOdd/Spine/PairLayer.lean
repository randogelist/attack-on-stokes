import Spine.PairCross

/-! Estimate the correction by integrating only between the two
cutoffs in cos² x. The derivative of -cos² x gives the width directly. -/

namespace SteklovOdd

open Set MeasureTheory

private theorem pairLayer_order {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ Real.pi / 2)
    (hxy : x ≤ y) : Real.cos y ^ 2 ≤ Real.cos x ^ 2 := by
  have hn := Real.cos_nonneg_of_mem_Icc
    (show y ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans (hx.trans hxy), hy⟩)
  exact pow_le_pow_left₀ hn (Real.cos_le_cos_of_nonneg_of_le_pi hx
    (by linarith only [hy, Real.pi_pos]) hxy) 2

private theorem pairLayer_cuts {q w : ℝ} (hq : 0 ≤ q) (hw : 0 ≤ w) (hu : q + w ≤ 1) :
    ∃ l r : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ Real.pi / 2 ∧ Real.cos l ^ 2 = q + w ∧
      q - w ≤ Real.cos r ^ 2 ∧ (Real.cos r ^ 2 ≤ q - w ∨ r = Real.pi / 2) := by
  have hc : Continuous (fun x : ℝ => Real.cos x ^ 2) := Real.continuous_cos.pow 2
  have h₀ : Real.cos 0 ^ 2 = 1 := by rw [Real.cos_zero, one_pow]
  have h₁ : Real.cos (Real.pi / 2) ^ 2 = 0 := by rw [Real.cos_pi_div_two]; norm_num
  obtain ⟨l, hl, he⟩ := intermediate_value_Icc' Real.pi_div_two_pos.le hc.continuousOn
    (show q + w ∈ Icc (Real.cos (Real.pi / 2) ^ 2) (Real.cos 0 ^ 2) from
      ⟨h₁.le.trans (add_nonneg hq hw), hu.trans h₀.ge⟩)
  change Real.cos l ^ 2 = q + w at he
  rcases le_total (q - w) 0 with h | h
  · exact ⟨l, Real.pi / 2, hl.1, hl.2, le_rfl, he, h.trans h₁.ge, Or.inr rfl⟩
  obtain ⟨r, hr, he'⟩ := intermediate_value_Icc' hl.2 hc.continuousOn
    (show q - w ∈ Icc (Real.cos (Real.pi / 2) ^ 2) (Real.cos l ^ 2) from
      ⟨h₁.le.trans h, by linarith only [he, hw]⟩)
  exact ⟨l, r, hl.1, hr.1, hr.2, he, he'.ge, Or.inl he'.le⟩

private theorem pairLayer_integral (l r : ℝ) :
    (∫ x in l..r, Real.sin (2 * x)) = Real.cos l ^ 2 - Real.cos r ^ 2 := by
  have hc : Continuous (fun x : ℝ => Real.sin (2 * x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hd (x : ℝ) : HasDerivAt (fun z : ℝ => -(Real.cos z * Real.cos z))
      (Real.sin (2 * x)) x := by
    have he : Real.sin (2 * x) =
        -(-Real.sin x * Real.cos x + Real.cos x * -Real.sin x) := by
      rw [Real.sin_two_mul]
      ring
    rw [he]
    exact ((Real.hasDerivAt_cos x).mul (Real.hasDerivAt_cos x)).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  ring

theorem pairCross_integral {b q : ℝ} (hb : b ^ 2 ≤ 1 / 10) (hq₀ : 0 ≤ q)
    (hq : q ≤ 2 / 5) :
    (∫ x in (0 : ℝ)..(Real.pi / 2), pairCross b q x) ≤ 6 / 5 * b ^ 2 := by
  have hu : |b| ≤ 1 := by
    linarith only [hb, sq_abs b, sq_nonneg (|b| - 1)]
  obtain ⟨l, r, hl, hlr, hr, he, he', hend⟩ := pairLayer_cuts hq₀
    (show 0 ≤ 3 / 5 * |b| by linarith only [abs_nonneg b]) (by linarith only [hu, hq])
  have hc := continuous_pairCross b q
  have outside {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ Real.pi / 2) (hst : s ≤ t)
      (ho : ∀ x ∈ Icc s t, 3 / 5 * |b| ≤ |Real.cos x ^ 2 - q|) :
      (∫ x in s..t, pairCross b q x) ≤ 0 := by
    calc
      _ ≤ ∫ _x in s..t, (0 : ℝ) := by
        refine intervalIntegral.integral_mono_on hst (hc.intervalIntegrable _ _)
          intervalIntegrable_const ?_
        intro x hx
        exact (pairCross_control hb hq ⟨hs.trans hx.1, hx.2.trans ht⟩).2 (ho x hx)
      _ = 0 := by simp
  have left : (∫ x in (0 : ℝ)..l, pairCross b q x) ≤ 0 := by
    apply outside le_rfl (hlr.trans hr) hl
    intro x hx
    apply le_trans _ (le_abs_self _)
    linarith only [he, pairLayer_order hx.1 (hlr.trans hr) hx.2]
  have right : (∫ x in r..(Real.pi / 2), pairCross b q x) ≤ 0 := by
    rcases hend with h | h
    · apply outside (hl.trans hlr) le_rfl hr
      intro x hx
      have ha := le_abs_self (-(Real.cos x ^ 2 - q))
      rw [abs_neg] at ha
      linarith only [h, pairLayer_order (hl.trans hlr) hx.2 hx.1, ha]
    · simp [h]
  have middle : (∫ x in l..r, pairCross b q x) ≤ 6 / 5 * b ^ 2 := by
    have hs : Continuous (fun x : ℝ => |b| * Real.sin (2 * x)) :=
      continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    calc
      _ ≤ ∫ x in l..r, |b| * Real.sin (2 * x) := by
        refine intervalIntegral.integral_mono_on hlr (hc.intervalIntegrable _ _)
          (hs.intervalIntegrable _ _) ?_
        intro x hx
        exact (pairCross_control hb hq ⟨hl.trans hx.1, hx.2.trans hr⟩).1
      _ = |b| * (Real.cos l ^ 2 - Real.cos r ^ 2) := by
        rw [intervalIntegral.integral_const_mul, pairLayer_integral]
      _ ≤ |b| * (6 / 5 * |b|) := mul_le_mul_of_nonneg_left
        (by linarith only [he, he']) (abs_nonneg _)
      _ = 6 / 5 * b ^ 2 := by rw [mul_left_comm, ← sq, sq_abs]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ l) (hc.intervalIntegrable l _),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable l r) (hc.intervalIntegrable r _)]
  linarith only [left, middle, right]

end SteklovOdd
