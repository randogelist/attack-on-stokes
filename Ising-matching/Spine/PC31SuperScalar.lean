import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
open Set
namespace IsingMatching
theorem PC31_SUPER_SCALAR (W D : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hc : ContinuousOn W (Icc a b))
    (ha : 0 ≤ W a)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt W (D t) t)
    (hs : ∀ t ∈ Ioo a b, 1-W t ≤ D t) :
    1-Real.exp (a-b) ≤ W b := by
  let F : ℝ → ℝ := fun t => (1-W t)*Real.exp t
  have hF : ContinuousOn F (Icc a b) :=
    (continuousOn_const.sub hc).mul Real.continuous_exp.continuousOn
  have hFd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt F ((1-W t-D t)*Real.exp t) t := by
    have hh := HasDerivAt.mul
      (HasDerivAt.sub (hasDerivAt_const t (1 : ℝ)) (hd t ht))
      (Real.hasDerivAt_exp t)
    convert hh using 1 <;> first | rfl | (simp only [Pi.sub_apply]; ring)
  have hm : AntitoneOn F (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hF
    · intro t ht
      rw [interior_Icc] at ht
      exact (hFd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hFd t ht).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (by linarith [hs t ht]) (Real.exp_pos t).le
  have hh := hm (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
    (show b ∈ Icc a b from ⟨hab,le_rfl⟩) hab
  change (1-W b)*Real.exp b ≤ (1-W a)*Real.exp a at hh
  have hb : (1-W b)*Real.exp b ≤ Real.exp a :=
    hh.trans (by nlinarith [Real.exp_pos a])
  have hk := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-b)).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      mul_one, ← Real.exp_add] at hk
  rw [← sub_eq_add_neg a b] at hk
  linarith
end IsingMatching

namespace IsingMatching
theorem PC31_SUPER_SCALAR_POS (W D : ℝ → ℝ) (a b : ℝ)
    (hab : a < b) (hc : ContinuousOn W (Icc a b))
    (ha : 0 ≤ W a)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt W (D t) t)
    (hs : ∀ t ∈ Ioo a b, 1-W t ≤ D t) :
    0 < W b := by
  have hh := PC31_SUPER_SCALAR W D a b hab.le hc ha hd hs
  have he : Real.exp (a-b) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (sub_neg.mpr hab)
  linarith

theorem PC31_SUPER_SCALAR_UNIFORM (W D : ℕ → ℝ → ℝ) (a b : ℝ)
    (hab : a < b)
    (hc : ∀ n, ContinuousOn (W n) (Icc a b))
    (ha : ∀ n, 0 ≤ W n a)
    (hd : ∀ n t, t ∈ Ioo a b → HasDerivAt (W n) (D n t) t)
    (hs : ∀ n t, t ∈ Ioo a b → 1-W n t ≤ D n t) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ W n b := by
  refine ⟨1-Real.exp (a-b), ?_, ?_⟩
  · have he : Real.exp (a-b) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (sub_neg.mpr hab)
    linarith
  · intro n
    exact PC31_SUPER_SCALAR (W n) (D n) a b hab.le (hc n) (ha n) (hd n) (hs n)

end IsingMatching

namespace IsingMatching
theorem PC31_SUPER_INF_POS (W D : ℕ → ℝ → ℝ) (a b : ℝ)
    (hab : a < b)
    (hc : ∀ n, ContinuousOn (W n) (Icc a b))
    (ha : ∀ n, 0 ≤ W n a)
    (hd : ∀ n t, t ∈ Ioo a b → HasDerivAt (W n) (D n t) t)
    (hs : ∀ n t, t ∈ Ioo a b → 1-W n t ≤ D n t) :
    0 < ⨅ n, W n b := by
  obtain ⟨c, hcpos, hbound⟩ := PC31_SUPER_SCALAR_UNIFORM W D a b hab hc ha hd hs
  exact hcpos.trans_le (le_ciInf hbound)
end IsingMatching
