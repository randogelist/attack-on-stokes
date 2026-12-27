import MMSMPhysical.LocalNative.Deterministic.PW.Spine.TorusEval
import Mathlib.Analysis.Calculus.MeanValue

/-! Compact uniform differentiation on the torus. This uses a genuine
one-sided velocity derivative at time zero. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology InnerProductSpace FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open CXCore
variable {d : ℕ}

namespace TorusDerivative
open AttackOnStokes.Bridges.D2_TORUS Asymptotics
def point (x : Fin d → ℝ) : Periodic.Torus d :=
  fun j => (x j : UnitAddCircle)

private theorem point_cube (y : Periodic.Torus d) :
    ∃ x ∈ Icc (0 : Fin d → ℝ) (fun _ => 1), point x = y := by
  have h (j : Fin d) : ∃ r ∈ Icc (0 : ℝ) 1, (r : UnitAddCircle) = y j := by
    change y j ∈ ((↑) : ℝ → UnitAddCircle) '' Icc (0 : ℝ) 1
    rw [show ((↑) : ℝ → UnitAddCircle) '' Icc (0 : ℝ) 1 = univ by
      simpa only [zero_add] using AddCircle.coe_image_Icc_eq (1 : ℝ) 0]
    exact mem_univ _
  choose x hx he using h
  exact ⟨x, ⟨fun j => (hx j).1, fun j => (hx j).2⟩, funext he⟩

variable {ν H : ℝ} {a : Physical.Field d} {u : Physical.Velocity d}
  {p : Periodic.Pressure d} {t : ℝ}

def speed (u : Physical.Velocity d) (t : ℝ) (i : Fin d) (y : Periodic.Torus d) :=
  derivWithin (fun s => u s y i) (Ici 0) t

theorem descend {f : Periodic.Torus d → ℝ} (h : Continuous (fun x : Fin d → ℝ => f (point x))) :
    Continuous f := by
  have hp : Continuous (point (d := d)) := by
    apply continuous_pi
    intro j
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply j)
  let K := Icc (0 : Fin d → ℝ) (fun _ => 1)
  have hK : IsCompact K := isCompact_Icc
  apply continuous_iff_isClosed.mpr
  intro s hs
  have he : f ⁻¹' s = point '' (K ∩ (fun x => f (point x)) ⁻¹' s) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := point_cube y
      exact ⟨x, ⟨hx,hy⟩, rfl⟩
    · rintro ⟨x,⟨_,hx⟩,rfl⟩
      exact hx
  rw [he]
  exact ((hK.inter_right (hs.preimage h)).image hp).isClosed

private theorem smooth_prefix (sol : Periodic.ClassicalOn ν a u p H)
    {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) H) (i : Fin d) :
    ContinuousOn (fun z : ℝ × (Fin d → ℝ) => speed u z.1 i (point z.2))
      (Icc 0 R ×ˢ univ) ∧
    ∀ s ∈ Icc (0 : ℝ) R, ∀ y, HasDerivWithinAt (fun r => u r y i) (speed u s i y) (Ici 0) s := by
  obtain ⟨A,hRA,hAH⟩ := exists_between hR.2
  let S := Icc (0 : ℝ) A ×ˢ (univ : Set (Fin d → ℝ))
  let F (z : ℝ × (Fin d → ℝ)) := u z.1 (point z.2) i
  let V (z : ℝ × (Fin d → ℝ)) := fderivWithin ℝ F S z (1,0)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have hs : ContDiffOn ℝ ∞ F S := by
    have hh : ContDiff ℝ ∞ (fun z : ℝ × (Fin d → ℝ) => (z.1, e z.2)) :=
      contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)
    exact (EuclideanSpace.proj i : Periodic.Space d →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (sol.smooth_velocity.comp hh.contDiffOn
        (fun _ hz => ⟨⟨hz.1.1, hz.1.2.trans_lt hAH⟩, mem_univ _⟩))
  have ud : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc (hR.1.trans hRA)).prod uniqueDiffOn_univ
  have hv : ContDiffOn ℝ ∞ V S := (hs.fderivWithin ud (by simp)).clm_apply contDiffOn_const
  have hD (s : ℝ) (hs' : s ∈ Icc (0 : ℝ) R) (x : Fin d → ℝ) :
      HasDerivWithinAt (fun r => u r (point x) i) (V (s,x)) (Ici 0) s := by
    have hu := (hs.differentiableOn (by simp) (s,x)
      ⟨⟨hs'.1, hs'.2.trans hRA.le⟩, mem_univ _⟩).hasFDerivWithinAt
    have hl : HasDerivWithinAt (fun r : ℝ => (r,x)) (1,0) (Icc 0 A) s :=
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x)).hasDerivWithinAt
    have hmap : MapsTo (fun r : ℝ => (r,x)) (Icc 0 A) S :=
      fun _ hr => ⟨hr,mem_univ x⟩
    have hloc : Icc (0 : ℝ) A ∈ 𝓝[Ici 0] s := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hs'.2.trans_lt hRA))] with r hr hlt
      exact ⟨hr, hlt.le⟩
    exact (hu.comp_hasDerivWithinAt_of_eq s hl hmap rfl).mono_of_mem_nhdsWithin hloc
  constructor
  · have hsub : Icc (0 : ℝ) R ×ˢ (univ : Set (Fin d → ℝ)) ⊆ S :=
      fun z hz => ⟨⟨hz.1.1, hz.1.2.trans hRA.le⟩, hz.2⟩
    apply (hv.continuousOn.mono hsub).congr
    exact fun z hz => (hD z.1 hz.1 z.2).derivWithin (uniqueDiffOn_Ici _ _ hz.1.1)
  · intro s hs' y
    obtain ⟨x, _, rfl⟩ := point_cube y
    exact (hD s hs' x).differentiableWithinAt.hasDerivWithinAt

theorem speed_cont (sol : Periodic.ClassicalOn ν a u p H)
    (ht : t ∈ Ico (0 : ℝ) H) (i : Fin d) : Continuous (speed u t i) := by
  obtain ⟨R,htR,hRH⟩ := exists_between ht.2
  have hc := (smooth_prefix sol (show R ∈ Ioo (0 : ℝ) H from ⟨ht.1.trans_lt htR,hRH⟩) i).1
  apply descend
  exact continuousOn_univ.mp (hc.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨⟨ht.1, htR.le⟩, mem_univ _⟩))

private def curve (sol : Periodic.ClassicalOn ν a u p H) (i : Fin d) (s : ℝ) :
    C(Periodic.Torus d, ℂ) := by
  classical
  exact if hs : s ∈ Ico (0 : ℝ) H then componentMap (admissible_at sol hs) i else 0

def tangentMap (sol : Periodic.ClassicalOn ν a u p H)
    (ht : t ∈ Ico (0 : ℝ) H) (i : Fin d) : C(Periodic.Torus d, ℂ) :=
  ⟨fun y => (speed u t i y : ℂ), Complex.continuous_ofReal.comp (speed_cont sol ht i)⟩

private theorem curve_deriv (sol : Periodic.ClassicalOn ν a u p H)
    (ht : t ∈ Ico (0 : ℝ) H) (i : Fin d) :
    HasDerivWithinAt (curve sol i) (tangentMap sol ht i) (Ici 0) t := by
  obtain ⟨R,htR,hRH⟩ := exists_between ht.2
  obtain ⟨hc,hd⟩ := smooth_prefix sol (show R ∈ Ioo (0 : ℝ) H from ⟨ht.1.trans_lt htR,hRH⟩) i
  let K := Icc (0 : ℝ) R ×ˢ Icc (0 : Fin d → ℝ) (fun _ => 1)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let V (z : ℝ × (Fin d → ℝ)) := speed u z.1 i (point z.2)
  have hu : UniformContinuousOn V K :=
    hk.uniformContinuousOn_of_continuous (hc.mono (fun _ h => ⟨h.1,mem_univ _⟩))
  rw [hasDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hstep⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htR),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)] with s hs hsr hst
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ ε * ‖s - t‖)).mpr
  intro y
  obtain ⟨x,hx,rfl⟩ := point_cube y
  let J := Icc (0 : ℝ) R ∩ Metric.ball t δ
  have hJ : Convex ℝ J := (convex_Icc _ _).inter (convex_ball _ _)
  have htJ : t ∈ J := ⟨⟨ht.1,htR.le⟩,Metric.mem_ball_self hδ⟩
  have hsJ : s ∈ J := ⟨⟨hs, hsr.le⟩,hst⟩
  let F (r : ℝ) := u r (point x) i - (r-t) * speed u t i (point x)
  let G (r : ℝ) := speed u r i (point x) - speed u t i (point x)
  have hF (r : ℝ) (hr : r ∈ J) : HasDerivWithinAt F (G r) J r := by
    have hl : HasDerivWithinAt (fun y : ℝ => (y-t) * speed u t i (point x))
        (speed u t i (point x)) J r :=
      (((hasDerivAt_id' r).sub_const t).mul_const (speed u t i (point x))).hasDerivWithinAt.congr_deriv
        (one_mul _)
    have hg := (hd r hr.1 (point x)).mono (show J ⊆ Ici 0 from fun _ h => h.1.1)
    exact hg.sub hl
  have hG (r : ℝ) (hr : r ∈ J) : ‖G r‖ ≤ ε := by
    have h : dist (V (r,x)) (V (t,x)) < ε := by
      apply hstep
      · exact ⟨hr.1,hx⟩
      · exact ⟨htJ.1,hx⟩
      · simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using
          (show dist r t < δ from hr.2)
    simpa only [G,V,dist_eq_norm] using h.le
  have hb := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le hF hG htJ hsJ
  have hs' : s ∈ Ico (0 : ℝ) H := ⟨hs, hsr.trans hRH⟩
  have es : curve sol i s = componentMap (admissible_at sol hs') i := by
    rw [curve, dif_pos hs']
  have et : curve sol i t = componentMap (admissible_at sol ht) i := by
    rw [curve, dif_pos ht]
  rw [es,et]
  change ‖(u s (point x) i : ℂ) - (u t (point x) i : ℂ) -
    (s-t) • (speed u t i (point x) : ℂ)‖ ≤ _
  rw [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    Complex.norm_real]
  rw [sub_right_comm]
  simpa only [F, sub_self, zero_mul, sub_zero] using hb

theorem coeff_deriv (sol : Periodic.ClassicalOn ν a u p H)
    (ht : t ∈ Ico (0 : ℝ) H) (i : Fin d) (k : Mode d) :
    HasDerivWithinAt (fun r => Physical.coeff (u r) k i)
      (haarCoefficient k (tangentMap sol ht i)) (Ici 0) t := by
  let L := (haarCoefficient k).restrictScalars ℝ
  refine (L.hasFDerivAt.comp_hasDerivWithinAt t (curve_deriv sol ht i)).congr_of_eventuallyEq_of_mem
    ?_ ht.1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds ht.2)] with r hr hlt
  change _ = haarCoefficient k (curve sol i r)
  have hrH : r ∈ Ico (0 : ℝ) H := ⟨hr,hlt⟩
  rw [curve, dif_pos hrH]
  exact (haarCoefficient_eq k (componentMap (admissible_at sol hrH) i)).symm

theorem transverse (sol : Periodic.ClassicalOn ν a u p H)
    (ht : t ∈ Ico (0 : ℝ) H) (k : Mode d) :
    ∑ i, (k i : ℂ) * haarCoefficient k (tangentMap sol ht i) = 0 := by
  let D (i : Fin d) := haarCoefficient k (tangentMap sol ht i)
  have hh : HasDerivWithinAt
      (fun r => ∑ i, (k i : ℂ) * Physical.coeff (u r) k i)
      (∑ i, (k i : ℂ) * D i) (Ici 0) t :=
    HasDerivWithinAt.fun_sum
      (A := fun i r => (k i : ℂ) * Physical.coeff (u r) k i)
      (A' := fun i => (k i : ℂ) * D i) (u := Finset.univ)
      (fun i _ => (coeff_deriv sol ht i k).const_mul _)
  have hc : HasDerivWithinAt (fun _ : ℝ => (0 : ℂ)) (∑ i, (k i : ℂ) * D i) (Ici 0) t := by
    refine hh.congr_of_eventuallyEq_of_mem ?_ ht.1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds ht.2)] with r hr hlt
    exact ((physical_constrained (admissible_at sol (t := r) ⟨hr,hlt⟩)).2.2.2 k).symm
  have hu := uniqueDiffOn_Ici (0 : ℝ) t ht.1
  exact (hc.derivWithin hu).symm.trans ((hasDerivWithinAt_const t (Ici 0) (0 : ℂ)).derivWithin hu)

end TorusDerivative

end MMSMPhysical.LocalNative.Deterministic.PW
end
