import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-! Concavity from differentiable lower supports with decreasing contact slopes.
Only the supporting function is differentiated at each point of contact. -/

namespace SteklovOdd

open Set Filter

private theorem lower_tangent_secant {b : ℝ} {F d : ℝ → ℝ}
    (hc : ContinuousOn F (Ioo 0 b)) (hanti : AntitoneOn d (Ioo 0 b))
    (ht : ∀ t ∈ Ioo (0 : ℝ) b, ∃ f : ℝ → ℝ,
      HasDerivAt f (d t) t ∧ f t = F t ∧ ∀ x ∈ Ioo (0 : ℝ) b, f x ≤ F x)
    {l r : ℝ} (hl : l ∈ Ioo 0 b) (hr : r ∈ Ioo 0 b) (hlr : l < r) :
    d r ≤ (F r - F l) / (r - l) ∧ (F r - F l) / (r - l) ≤ d l := by
  have hsub : Icc l r ⊆ Ioo (0 : ℝ) b := fun _ hx =>
    ⟨hl.1.trans_le hx.1, hx.2.trans_lt hr.2⟩
  have peak (s : ℝ) : ∃ t ∈ Icc l r,
      (∀ x ∈ Icc l r, F x - s * x ≤ F t - s * t) ∧
      (l < t → s ≤ d t) ∧ (t < r → d t ≤ s) := by
    have hg : ContinuousOn (fun x => F x - s * x) (Icc l r) :=
      (hc.mono hsub).sub (continuous_const.mul continuous_id).continuousOn
    obtain ⟨t, hti, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨l, le_rfl, hlr.le⟩ hg
    obtain ⟨f, hd, he, hf⟩ := ht t (hsub hti)
    have hfx (x : ℝ) (hx : x ∈ Icc l r) : f x - s * x ≤ f t - s * t := by
      rw [he]
      exact (sub_le_sub (hf x (hsub hx)) (le_refl (s * x))).trans (hmax hx)
    obtain ⟨hdL, hdR⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd
    refine ⟨t, hti, isMaxOn_iff.mp hmax, ?_, ?_⟩
    · intro hlt
      apply ge_of_tendsto hdL
      filter_upwards [Ioo_mem_nhdsLT hlt] with x hx
      rw [slope_comm, slope_def_field, le_div_iff₀ (sub_pos.mpr hx.2)]
      linarith only [hfx x ⟨hx.1.le, hx.2.le.trans hti.2⟩]
    · intro htr
      apply le_of_tendsto hdR
      filter_upwards [Ioo_mem_nhdsGT htr] with x hx
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hx.1)]
      linarith only [hfx x ⟨hti.1.trans hx.1.le, hx.2.le⟩]
  constructor
  · apply le_of_not_gt
    intro h
    obtain ⟨s, hs, hsd⟩ := exists_between h
    obtain ⟨t, hti, hmax, _, hright⟩ := peak s
    have htr : t < r := by
      refine lt_of_le_of_ne hti.2 ?_
      intro he
      subst t
      linarith only [hmax l ⟨le_rfl, hlr.le⟩, (div_lt_iff₀ (sub_pos.mpr hlr)).mp hs]
    exact (not_lt_of_ge ((hanti (hsub hti) hr hti.2).trans (hright htr))) hsd
  · apply le_of_not_gt
    intro h
    obtain ⟨s, hds, hs⟩ := exists_between h
    obtain ⟨t, hti, hmax, hleft, _⟩ := peak s
    have hlt : l < t := by
      refine lt_of_le_of_ne hti.1 ?_
      intro he
      subst t
      linarith only [hmax r ⟨hlr.le, le_rfl⟩, (lt_div_iff₀ (sub_pos.mpr hlr)).mp hs]
    exact (not_lt_of_ge ((hleft hlt).trans (hanti hl (hsub hti) hti.1))) hds

theorem concaveOn_of_lower_tangents {b : ℝ} {F d : ℝ → ℝ}
    (hc : ContinuousOn F (Ioo 0 b)) (hanti : AntitoneOn d (Ioo 0 b))
    (ht : ∀ t ∈ Ioo (0 : ℝ) b, ∃ f : ℝ → ℝ,
      HasDerivAt f (d t) t ∧ f t = F t ∧ ∀ x ∈ Ioo (0 : ℝ) b, f x ≤ F x) :
    ConcaveOn ℝ (Ioo 0 b) F := by
  apply concaveOn_of_slope_anti_adjacent (convex_Ioo 0 b)
  intro x y z hx hz hxy hyz
  have hy : y ∈ Ioo (0 : ℝ) b := ⟨hx.1.trans hxy, hyz.trans hz.2⟩
  exact (lower_tangent_secant hc hanti ht hy hz hyz).2.trans
    (lower_tangent_secant hc hanti ht hx hy hxy).1

end SteklovOdd
