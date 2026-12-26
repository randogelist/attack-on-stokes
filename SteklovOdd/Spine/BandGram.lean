import Spine.CosinePrimitive
import Spine.CosineWindow

/-! An explicit finite Gram matrix for the odd cosine trial functions. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

/-- The zero-frequency value is the length of one centered arc. -/
noncomputable def windowMoment (α w : ℝ) : ℝ :=
  if w = 0 then Real.pi * α else 2 * Real.sin (w * (Real.pi * α / 2)) / w

noncomputable def bandEntry (α : ℝ) (i j : ℕ) : ℝ :=
  windowMoment α (2 * ((i : ℝ) - j)) + windowMoment α (2 * ((i : ℝ) + j + 1))

theorem integral_windowMoment (α w : ℝ) :
    (∫ x in -(Real.pi * α / 2)..(Real.pi * α / 2), Real.cos (w * x)) =
      windowMoment α w := by
  by_cases hw : w = 0
  · rw [windowMoment, if_pos hw]
    simp only [hw, zero_mul, Real.cos_zero,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  · have hd (t : ℝ) : HasDerivAt (fun x : ℝ => Real.sin (w * x) / w)
        (Real.cos (w * t)) t := by
      simpa only [mul_one, mul_div_cancel_right₀ _ hw] using
        (((hasDerivAt_id' t).const_mul w).sin.div_const w)
    have hc : Continuous (fun x : ℝ => Real.cos (w * x)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable _ _), mul_neg, Real.sin_neg, windowMoment, if_neg hw]
    ring

/-- The factor two from the second arc cancels the half in the cosine
product formula. Signed differences avoid truncated natural subtraction. -/
theorem integral_bandEntry (α : ℝ) (i j : ℕ) :
    2 * (∫ x in -(Real.pi * α / 2)..(Real.pi * α / 2),
      Real.cos ((modeFreq 1 i : ℝ) * x) * Real.cos ((modeFreq 1 j : ℝ) * x)) =
        bandEntry α i j := by
  let d := 2 * ((i : ℝ) - j)
  let s := 2 * ((i : ℝ) + j + 1)
  have hd : d = (modeFreq 1 i : ℝ) - (modeFreq 1 j : ℝ) := by
    simp only [d, modeFreq, Nat.mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hs : s = (modeFreq 1 i : ℝ) + (modeFreq 1 j : ℝ) := by
    simp only [s, modeFreq, Nat.mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have he (x : ℝ) :
      2 * (Real.cos ((modeFreq 1 i : ℝ) * x) * Real.cos ((modeFreq 1 j : ℝ) * x)) =
        Real.cos (d * x) + Real.cos (s * x) := by
    rw [hd, hs, sub_mul, add_mul, Real.cos_sub, Real.cos_add]
    ring
  have hc (w : ℝ) : Continuous (fun x : ℝ => Real.cos (w * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [← intervalIntegral.integral_const_mul, bandEntry]
  simp only [he]
  rw [intervalIntegral.integral_add ((hc d).intervalIntegrable _ _) ((hc s).intervalIntegrable _ _),
    integral_windowMoment, integral_windowMoment]

/-- The two-arc mass is an explicit quadratic form on the finite support.
The entries depend only on the arc fraction and the two mode indices. -/
theorem band_gram {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (a : ℕ →₀ ℝ) :
    bdryL2 (symArcs α 2) (baseMode 1 a) =
      ∑ i ∈ a.support, ∑ j ∈ a.support, a i * a j * bandEntry α i j := by
  have hp : Function.Periodic (fun x => (trigEval (baseMode 1 a) x) ^ 2) Real.pi := by
    intro x
    have h := eval_baseMode_anti Nat.one_pos a x
    rw [Nat.mul_one, Nat.cast_ofNat, show 2 * Real.pi / 2 = Real.pi by ring] at h
    simp only [h, neg_sq]
  have hc : Continuous (fun x => (trigEval (baseMode 1 a) x) ^ 2) :=
    (continuous_pow 2).comp (analyticOnNhd_trigEval _).continuous
  let C (i : ℕ) (x : ℝ) := a i * Real.cos ((modeFreq 1 i : ℝ) * x)
  let F (x : ℝ) := ∑ i ∈ a.support, C i x
  have hC (i : ℕ) : Continuous (C i) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hF : Continuous F := by
    unfold F
    exact continuous_finsetSum a.support (fun i _ => hC i)
  have hpair (i j : ℕ) :
      2 * (∫ x in -(Real.pi * α / 2)..(Real.pi * α / 2), C i x * C j x) =
        a i * a j * bandEntry α i j := by
    have he (x : ℝ) : C i x * C j x = a i * a j *
        (Real.cos ((modeFreq 1 i : ℝ) * x) * Real.cos ((modeFreq 1 j : ℝ) * x)) := by
      unfold C
      ring
    simp only [he]
    rw [intervalIntegral.integral_const_mul, mul_left_comm (2 : ℝ), integral_bandEntry]
  have he (x : ℝ) : F x ^ 2 = ∑ i ∈ a.support, C i x * F x := by
    rw [pow_two]
    exact Finset.sum_mul a.support (fun i => C i x) (F x)
  rw [bdryL2, two_arc_window_integral ha hc hp]
  simp only [eval_baseMode]
  change 2 * (∫ x in -(Real.pi * α / 2)..(Real.pi * α / 2), F x ^ 2) = _
  simp only [he]
  rw [intervalIntegral.integral_finsetSum (s := a.support) (f := fun i x => C i x * F x)
    (fun i _ => ((hC i).mul hF).intervalIntegrable _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [F, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (s := a.support) (f := fun j x => C i x * C j x)
    (fun j _ => ((hC i).mul (hC j)).intervalIntegrable _ _), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => hpair i j)

end SteklovOdd
