import Spine.HalfExcess

/-! A threshold separating the two end intervals from the middle turns
the excess cost into the exact squared mass on those intervals. -/

namespace SteklovOdd

open Set MeasureTheory

noncomputable def tailMass (t : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..(Real.pi * t / 2), f x ^ 2) +
    (∫ x in (Real.pi - Real.pi * t / 2)..Real.pi, f x ^ 2)

private theorem excess_integral_on_tail {f : ℝ → ℝ} {a b q : ℝ}
    (hf : Continuous f) (hab : a ≤ b) (hq : ∀ x ∈ Icc a b, q ≤ f x ^ 2) :
    (∫ x in a..b, max (f x ^ 2 - q) 0) = (∫ x in a..b, f x ^ 2) - (b - a) * q := by
  calc
    _ = ∫ x in a..b, f x ^ 2 - q := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      exact max_eq_left (sub_nonneg.mpr (hq x hx))
    _ = _ := by
      rw [intervalIntegral.integral_sub (f := fun x => f x ^ 2) (g := fun _ => q)
        ((hf.pow 2).intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]

theorem excessCost_eq_tailMass_of_threshold {f : ℝ → ℝ} {t q : ℝ}
    (hf : Continuous f) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hl : ∀ x ∈ Icc (0 : ℝ) (Real.pi * t / 2), q ≤ f x ^ 2)
    (hm : ∀ x ∈ Icc (Real.pi * t / 2) (Real.pi - Real.pi * t / 2), f x ^ 2 ≤ q)
    (hr : ∀ x ∈ Icc (Real.pi - Real.pi * t / 2) Real.pi, q ≤ f x ^ 2) :
    excessCost f t 0 q = tailMass t f := by
  have ha := (half_pos (mul_pos Real.pi_pos ht.1)).le
  have hb := sub_le_self Real.pi ha
  have hab : Real.pi * t / 2 ≤ Real.pi - Real.pi * t / 2 := by
    linarith only [mul_le_mul_of_nonneg_left ht.2.le Real.pi_pos.le]
  have hc : Continuous (fun x => max (f x ^ 2 - q) 0) :=
    ((hf.pow 2).sub continuous_const).max continuous_const
  have hz : (∫ x in (Real.pi * t / 2)..(Real.pi - Real.pi * t / 2),
      max (f x ^ 2 - q) 0) = 0 := by
    calc
      _ = ∫ _ in (Real.pi * t / 2)..(Real.pi - Real.pi * t / 2), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hab] at hx
        exact max_eq_right (sub_nonpos.mpr (hm x hx))
      _ = 0 := by simp
  simp only [excessCost, sub_zero, tailMass]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (Real.pi * t / 2)) (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (Real.pi * t / 2) (Real.pi - Real.pi * t / 2))
      (hc.intervalIntegrable _ _),
    hz, excess_integral_on_tail hf ha hl, excess_integral_on_tail hf hb hr]
  ring

theorem excessCost_eq_tailMass {f : ℝ → ℝ} {t : ℝ}
    (hf : Continuous f) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hanti : AntitoneOn f (Icc (0 : ℝ) Real.pi))
    (hbal : f (Real.pi * t / 2) = -f (Real.pi - Real.pi * t / 2)) :
    excessCost f t 0 ((f (Real.pi * t / 2)) ^ 2) = tailMass t f := by
  let a := Real.pi * t / 2
  let b := Real.pi - a
  change f a = -f b at hbal
  have ha : 0 ≤ a := (half_pos (mul_pos Real.pi_pos ht.1)).le
  have hb : b ≤ Real.pi := sub_le_self _ ha
  have hab : a ≤ b := by
    unfold b a
    linarith only [mul_le_mul_of_nonneg_left ht.2.le Real.pi_pos.le]
  have ha' : a ∈ Icc (0 : ℝ) Real.pi := ⟨ha, hab.trans hb⟩
  have hb' : b ∈ Icc (0 : ℝ) Real.pi := ⟨ha.trans hab, hb⟩
  have hfa : 0 ≤ f a := by linarith only [hanti ha' hb' hab, hbal]
  refine excessCost_eq_tailMass_of_threshold (q := f a ^ 2) hf ht ?_ ?_ ?_
  · intro x hx
    exact pow_le_pow_left₀ hfa (hanti ⟨hx.1, hx.2.trans ha'.2⟩ ha' hx.2) 2
  · intro x hx
    have hx' : x ∈ Icc (0 : ℝ) Real.pi := ⟨ha.trans hx.1, hx.2.trans hb⟩
    have hu := hanti ha' hx' hx.1
    have hl : -f a ≤ f x := by linarith only [hbal, hanti hx' hb' hx.2]
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  · intro x hx
    have h : f a ≤ -f x := by
      rw [hbal]
      exact neg_le_neg (hanti hb' ⟨hb'.1.trans hx.1, hx.2⟩ hx.1)
    simpa only [neg_sq] using pow_le_pow_left₀ hfa h 2

theorem tailMass_fold {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    tailMass t f = ∫ x in (0 : ℝ)..(Real.pi * t / 2), f x ^ 2 + f (Real.pi - x) ^ 2 := by
  have hc : Continuous (fun x => f (Real.pi - x) ^ 2) :=
    (hf.comp (continuous_const.sub continuous_id)).pow 2
  rw [tailMass, intervalIntegral.integral_add (f := fun x => f x ^ 2)
      (g := fun x => f (Real.pi - x) ^ 2) ((hf.pow 2).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left (fun x => f x ^ 2), sub_zero]

theorem tailMass_of_antisymm {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ)
    (h : ∀ x : ℝ, f (Real.pi - x) = -f x) :
    tailMass t f = 2 * ∫ x in (0 : ℝ)..(Real.pi * t / 2), f x ^ 2 := by
  rw [tailMass_fold hf, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [h, neg_sq, two_mul]

end SteklovOdd
