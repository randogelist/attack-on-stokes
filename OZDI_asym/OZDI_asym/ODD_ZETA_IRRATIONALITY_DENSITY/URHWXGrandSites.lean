import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandMultiplicity
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandClusters

/-!
# Finite sites and disjoint disks for a Grand completion

Include even the zeros on the boundary of the outer closed disk. At each
site the analytic unit is nonzero on a doubled disk, which separates the
smaller disks without any global spacing estimate.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter Metric
open scoped Topology

variable {Z : ℂ → Prop} {D : Completion Z} {E : EulerData}

namespace Completion

theorem finite_sites (D : Completion Z) {K : Set ℂ} (hK : IsCompact K) :
    ∃ s : Finset D.Root, ∀ i : D.Root, i.val ∈ K → i ∈ s := by
  classical
  have ha : AnalyticOnNhd ℂ D.H Set.univ := fun z _ => D.entire.analyticAt z
  have hc : {z : ℂ | D.H z = 0}ᶜ ∈ codiscrete ℂ :=
    ha.preimage_zero_mem_codiscrete D.anchor_ne
  have hf : (K \ {z : ℂ | D.H z = 0}ᶜ).Finite :=
    hK.finite_sdiff_of_mem_codiscreteWithin (codiscreteWithin_mono (Set.subset_univ K) hc)
  let v : D.Root → ℂ := Subtype.val
  have hv : Function.Injective v := Subtype.val_injective
  have hs := hf.preimage hv.injOn
  refine ⟨hs.toFinset, fun i hi => hs.mem_toFinset.mpr ?_⟩
  exact ⟨hi, fun h => h i.property⟩

theorem in_outer_disk (i : D.Root) (N : ℕ) (hi : |i.val.im| < (N : ℝ) + 1) :
    i.val ∈ closedBall (0 : ℂ) ((N : ℝ) + 3) := by
  have hl : -i.val.re ≤ 1/2 := D.strip _ (D.fe.reflect i.property)
  have hr : i.val.re ≤ 1/2 := D.strip _ i.property
  have hx : |i.val.re| ≤ 1/2 := abs_le.mpr ⟨by linarith, hr⟩
  rw [mem_closedBall_iff_norm, sub_zero]
  linarith [Complex.norm_le_abs_re_add_abs_im i.val]

theorem isolating_disk (i : D.Root) :
    ∃ r : ℝ, 0 < r ∧ (∀ j : D.Root, j ≠ i → 2*r < dist j.val i.val) ∧
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (closedBall i.val r) ∧
        (∀ w ∈ closedBall i.val r, g w ≠ 0) ∧
        Set.EqOn D.H (fun w => (w-i.val)^(D.mass i) * g w) (closedBall i.val r) := by
  have hn : analyticOrderAt D.H i.val ≠ ⊤ := by
    intro ht
    have he := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero i.val D.entire.analyticAt).mp ht
    exact D.anchor_ne (congrFun he (5/2))
  obtain ⟨g, hg, hg0, he⟩ :=
    ((D.entire.analyticAt i.val).analyticOrderNatAt_eq_iff hn (n := D.mass i)).mp rfl
  have hnear : ∀ᶠ w in 𝓝 i.val, DifferentiableAt ℂ g w ∧ g w ≠ 0 ∧
      D.H w = (w-i.val)^(D.mass i) * g w := by
    filter_upwards [hg.eventually_analyticAt, hg.continuousAt.eventually_ne hg0, he]
      with w hw hw₀ hwe
    exact ⟨hw.differentiableAt, hw₀, by simpa only [smul_eq_mul] using hwe⟩
  obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  have hsmall : closedBall i.val (s/3) ⊆ ball i.val s := closedBall_subset_ball (by linarith)
  refine ⟨s/3, by positivity, ?_, g, fun w hw => (hball w (hsmall hw)).1.differentiableWithinAt,
    fun w hw => (hball w (hsmall hw)).2.1, fun w hw => (hball w (hsmall hw)).2.2⟩
  intro j hj
  by_contra! hdist
  have hj' : j.val ∈ ball i.val s := mem_ball.mpr (by linarith)
  obtain ⟨_, hjg, heq⟩ := hball j.val hj'
  have hne : j.val ≠ i.val := fun h => hj (Subtype.ext h)
  exact (mul_ne_zero (pow_ne_zero (D.mass i) (sub_ne_zero.mpr hne)) hjg)
    (heq.symm.trans j.property)

end Completion

namespace Approximation

theorem on_compact (h : Approximation D E) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun X w => (E.poly X).eval w) D.H atTop K :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp h.compact K
    (Set.subset_univ _) hK

theorem at_site (h : Approximation D E) (i : D.Root) :
    ∃ (r : ℝ) (b : Fin (D.mass i) → ℕ → ℂ),
      0 < r ∧ (∀ j : D.Root, j ≠ i → 2*r < dist j.val i.val) ∧
      (∀ k, Tendsto (b k) atTop (𝓝 i.val)) ∧
      ∀ᶠ X in atTop, (E.poly X).roots.filter (fun w => ‖w-i.val‖ ≤ r) =
        (Finset.univ : Finset (Fin (D.mass i))).val.map (fun k => b k X) := by
  obtain ⟨r, hr, hsep, g, hg, hne, he⟩ := Completion.isolating_disk i
  have hu := (h.on_compact (isCompact_closedBall i.val r)).congr_right he
  obtain ⟨b, hb, hroots⟩ := Disk.multiplicity (D.mass i) hr hg hne
    (Eventually.of_forall E.poly_ne_zero) hu
  exact ⟨r, b, hr, hsep, hb, hroots⟩

end Approximation

end Secondgen.Admission.OddURH.GrandReadout

end
