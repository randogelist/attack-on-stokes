import Ramanujanse.T3Liouville.Converse.Spine.Resolvent
import Ramanujanse.T3Liouville.Converse.Spine.Occupation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A finite-prefix form of the comparison in (15). A bound from below
on the entire orbit removes the terminal term. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory
open scoped Interval Topology

namespace T3Liouville.Converse

theorem prefix_right {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (prefixCost f) (f t) (Ici 0) t := by
  let f₀ := fun x : ℝ => f (max x 0)
  have hc : Continuous f₀ :=
    hf.comp_continuous (f := fun x : ℝ => max x 0) (continuous_id.max continuous_const)
      (fun x => Set.mem_Ici.mpr (le_max_right x (0 : ℝ)))
  have h : HasDerivWithinAt (prefixCost f₀) (f₀ t) (Ici 0) t :=
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt
  have hval : f₀ t = f t := by
    simp only [f₀, max_eq_left ht]
  rw [hval] at h
  refine h.congr_of_mem ?_ ht
  intro b hb
  have he : EqOn f f₀ (uIcc 0 b) := by
    rw [uIcc_of_le (show 0 ≤ b from hb)]
    intro x hx
    simp only [f₀, max_eq_left hx.1]
  exact intervalIntegral.integral_congr he

def fade (l : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (-l * prefixCost w t)

def discountedCost (l : ℝ) (w f : ℝ → ℝ) (t : ℝ) : ℝ :=
  prefixCost (fun x => fade l w x * f x) t

theorem discounted_le {l L : ℝ} {w f y : ℝ → ℝ} (hl : 0 < l)
    (hw : ContinuousOn w (Ici 0)) (hf : ContinuousOn f (Ici 0))
    (hw1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ w t) (hf0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t)
    (hL : ∀ t : ℝ, 0 ≤ t → L ≤ y t)
    (hd : ∀ t : ℝ, 0 ≤ t → ∃ d : ℝ, HasDerivWithinAt y d (Ici 0) t ∧
      d ≤ l * w t * y t - f t) (t : ℝ) (ht : 0 ≤ t) :
    discountedCost l w f t ≤ y 0 := by
  have hnn : 0 ≤ y t := by
    apply le_of_not_gt
    intro hn
    have hc : 0 < -(l * y t) := neg_pos.mpr (mul_neg_of_pos_of_neg hl hn)
    have hfalse : y t < y t := by
      refine forced_above (hL t ht) hc hL ?_ t ht
      intro s hs
      obtain ⟨d, hder, hle⟩ := hd s hs
      refine ⟨d, hder, fun hy => ?_⟩
      rw [neg_neg]
      have hls : l ≤ l * w s := le_mul_of_one_le_right hl.le (hw1 s hs)
      exact hle.trans ((sub_le_self _ (hf0 s hs)).trans
        ((mul_le_mul_of_nonneg_left hy (hl.le.trans hls)).trans
          (mul_le_mul_of_nonpos_right hls hn.le)))
    exact (lt_irrefl _) hfalse
  let V := fun x => fade l w x * y x + discountedCost l w f x
  have hfade : ∀ x : ℝ, 0 ≤ x →
      HasDerivWithinAt (fade l w) (fade l w x * (-l * w x)) (Ici 0) x :=
    fun _ hx => ((prefix_right hw hx).const_mul (-l)).exp
  have he : ContinuousOn (fade l w) (Ici 0) :=
    fun x hx => (hfade x hx).continuousWithinAt
  have hdiff : ∀ x : ℝ, 0 ≤ x → ∃ d : ℝ, HasDerivWithinAt V d (Ici 0) x ∧ d ≤ 0 := by
    intro x hx
    obtain ⟨d, hder, hle⟩ := hd x hx
    refine ⟨_, ((hfade x hx).mul hder).add (prefix_right (he.mul hf) hx), ?_⟩
    have hr := mul_le_mul_of_nonneg_left hle (show 0 ≤ fade l w x from (Real.exp_pos _).le)
    change fade l w x * (-l * w x) * y x + fade l w x * d + fade l w x * f x ≤ 0
    linarith only [hr]
  have hcont : ContinuousOn V (Ici 0) := by
    intro x hx
    obtain ⟨_, hder, _⟩ := hdiff x hx
    exact hder.continuousWithinAt
  have hm : AntitoneOn V (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont ?_ ?_
    · rw [interior_Ici]
      intro x hx
      have hx' : 0 < x := hx
      obtain ⟨_, hder, _⟩ := hdiff x hx'.le
      exact (hder.hasDerivAt (Ici_mem_nhds hx')).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      have hx' : 0 < x := hx
      obtain ⟨_, hder, hle⟩ := hdiff x hx'.le
      exact (hder.hasDerivAt (Ici_mem_nhds hx')).deriv.trans_le hle
  have hzero : V 0 = y 0 := by
    simp [V, discountedCost, fade, prefixCost]
  exact (le_add_of_nonneg_left (mul_nonneg (show 0 ≤ fade l w t from (Real.exp_pos _).le) hnn)).trans
    ((hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht).trans_eq hzero)

end T3Liouville.Converse
end
