import GGHResidualPhysical.Spine.Trace

noncomputable section
namespace GGHResidualPhysical
open GGHResidualCH GGHResidualCH.Window Set MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

theorem prefix_mono {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ x in (0:ℝ)..s, f x) ≤ ∫ x in (0:ℝ)..t, f x :=
  intervalIntegral.integral_mono_interval le_rfl hs hst (Eventually.of_forall hn)
    (hf.intervalIntegrable _ _)

variable {S H W Z : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

namespace Scale
variable {X : Scale S H W Z} {a : S} {n : ℕ} {t s : ℝ}
  {i j : Option (ℝ → Z)} {v w : Trace H}

theorem Strong.cut (h : X.Strong t v) (hs : 0 < s) (hst : s ≤ t) :
    X.Strong s (v.cut hs) := by
  obtain ⟨d, z, hd, hz, he, hp⟩ := h
  have hm : volume.restrict (Ioc 0 s) ≤ volume.restrict (Ioc 0 t) :=
    Measure.restrict_mono (Ioc_subset_Ioc le_rfl hst) le_rfl
  refine ⟨d, z, hd.mono_measure hm, hz.mono_measure hm, ?_, ?_⟩
  · filter_upwards [ae_mono hm he, ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx hx'
    rw [v.cut_eq hs (Ioc_subset_Icc_self hx')]
    exact hx
  · intro x hx
    rw [v.cut_eq hs hx, v.cut_eq hs (left_mem_Icc.mpr hs.le)]
    exact hp x ⟨hx.1, hx.2.trans hst⟩

theorem Lift.cut (h : X.Lift a n t i v) (hs : 0 < s) (hst : s ≤ t) :
    X.Lift a n s i (v.cut hs) := by
  refine ⟨hs, hst.trans h.2.1, ⟨rfl, h.2.2.1.2.cut hs hst⟩, ?_, ?_⟩
  · change X.incl ((v.cut hs).u 0) = X.incl (X.data a)
    rw [v.cut_eq hs (left_mem_Icc.mpr hs.le), h.initial]
  · have he := (ae_restrict_iff' measurableSet_Ioc).mp h.2.2.2.2
    have hn : ∀ᵐ x : ℝ ∂volume, x ≠ s := Measure.ae_ne volume s
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [he, hn] with x hx hx' hxs
    have hmem : x ∈ Ioo 0 s := ⟨hxs.1, lt_of_le_of_ne hxs.2 hx'⟩
    have hl : X.chart.state (v.cut hs) =ᶠ[𝓝 x] X.chart.state v := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with y hy
      exact congrArg X.incl (v.cut_eq hs (Ioo_subset_Icc_self hy))
    have hh : X.chart.high (v.cut hs) x = X.chart.high v x :=
      congrArg X.high (v.cut_eq hs (Ioc_subset_Icc_self hxs))
    rw [hh, hl.deriv_eq, hl.eq_of_nhds]
    exact hx ⟨hxs.1, hxs.2.trans hst⟩

theorem contCrit (X : Scale S H W Z) (v : Trace H) :
    Continuous (X.chart.critical v) := X.χcont.comp v.cont

theorem action_cut (X : Scale S H W Z) (v : Trace H) (hs : 0 < s) (hb : s ≤ v.b) :
    X.action (v.cut hs) ≤ X.action v := by
  unfold action Chart.cost
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg X.positive.le 3))
  change (∫ x in (0:ℝ)..s, X.chart.critical (v.cut hs) x ^ 4) ≤ _
  refine le_trans (le_of_eq ?_) (prefix_mono ((X.contCrit v).pow 4)
    (fun x => by dsimp; positivity) hs.le hb)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hs.le]
  intro x hx
  change X.χ ((v.cut hs).u x) ^ 4 = X.χ (v.u x) ^ 4
  rw [v.cut_eq hs hx]

end Scale
end GGHResidualPhysical
end
