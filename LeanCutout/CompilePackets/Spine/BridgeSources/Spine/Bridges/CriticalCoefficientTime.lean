import Spine.Bridges.CriticalTimeRegularity

namespace AttackOnStokes.Bridges.CriticalCoefficientTime
open MeasureTheory Set Filter FourierTrace StokesSpectrum CriticalEndpoint
open scoped ENNReal Interval Topology ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 850000

section closedGraph
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private theorem pairIntegral (G : Submodule ℝ (E × Y)) (closed : IsClosed (G : Set (E × Y)))
    {a b : ℝ} (hab : a ≤ b) (dx : ℝ → E) (dy : ℝ → Y)
    (cx : ContinuousOn dx (Icc a b)) (cy : ContinuousOn dy (Icc a b))
    (h : ∀ t ∈ Icc a b, (dx t,dy t) ∈ G) :
    ((∫ t in a..b, dx t),(∫ t in a..b, dy t)) ∈ G := by
  let : CompleteSpace G := closed.completeSpace_coe
  let q (t : ℝ) : G := if ht : t ∈ Icc a b then ⟨(dx t,dy t),h t ht⟩ else 0
  have rep (t : ℝ) (ht : t ∈ Icc a b) : (q t).val = (dx t,dy t) := by simp only [q,dif_pos ht]
  have cq : ContinuousOn q (Icc a b) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let g (t : Icc a b) : G := ⟨(dx t,dy t),h t t.property⟩
    have cg : Continuous g := ((continuousOn_iff_continuous_domRestrict.mp cx).prodMk
      (continuousOn_iff_continuous_domRestrict.mp cy)).subtype_mk _
    exact cg.congr (fun t => Subtype.ext (rep t t.property).symm)
  have hi := cq.intervalIntegrable_of_Icc hab (μ:=volume)
  let z : G := ∫ t in a..b, q t
  let L := (ContinuousLinearMap.fst ℝ E Y).comp G.subtypeL
  let R := (ContinuousLinearMap.snd ℝ E Y).comp G.subtypeL
  have left : z.val.1 = ∫ t in a..b, dx t := by
    refine (L.intervalIntegral_comp_comm hi).symm.trans (intervalIntegral.integral_congr ?_)
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact congrArg Prod.fst (rep t ht)
  have right : z.val.2 = ∫ t in a..b, dy t := by
    refine (R.intervalIntegral_comp_comm hi).symm.trans (intervalIntegral.integral_congr ?_)
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact congrArg Prod.snd (rep t ht)
  have e : z.val = ((∫ t in a..b, dx t),(∫ t in a..b, dy t)) := Prod.ext left right
  exact e ▸ z.property

/-- A continuous rate in the closed graph of a single-valued (possibly unbounded)
linear operator transfers the time derivative to the stronger target norm. -/
theorem liftDerivative (G : Submodule ℝ (E × Y)) (closed : IsClosed (G : Set (E × Y)))
    (single : ∀ {x : E} {y z : Y}, (x,y) ∈ G → (x,z) ∈ G → y = z)
    {a b : ℝ} (hab : a < b) (x dx : ℝ → E) (y dy : ℝ → Y)
    (cdx : ContinuousOn dx (Icc a b)) (cdy : ContinuousOn dy (Icc a b))
    (hdx : ∀ t ∈ Icc a b, HasDerivWithinAt x (dx t) (Icc a b) t)
    (state : ∀ t ∈ Icc a b, (x t,y t) ∈ G) (rate : ∀ t ∈ Icc a b, (dx t,dy t) ∈ G) :
    ∀ t ∈ Icc a b, HasDerivWithinAt y (dy t) (Icc a b) t := by
  have cx : ContinuousOn x (Icc a b) := fun t ht => (hdx t ht).continuousWithinAt
  apply GraphReadout.derivativeOfZeroResidual hab y dy cdy (0:ℝ) rfl (fun _ _ => 0) (fun _ => rfl)
  intro t ht
  rw [add_zero]
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have xint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (cx.mono sub)
    (fun z hz => (hdx z (sub (Ioo_subset_Icc_self hz))).hasDerivAt
      (Icc_mem_nhds hz.1 (hz.2.trans_le ht.2))) ((cdx.mono sub).intervalIntegrable_of_Icc ht.1)
  have pair := G.add_mem (state a (left_mem_Icc.mpr hab.le))
    (pairIntegral G closed ht.1 dx dy (cdx.mono sub) (cdy.mono sub) (fun z hz => rate z (sub hz)))
  change (x a + ∫ z in a..t, dx z,y a + ∫ z in a..t, dy z) ∈ G at pair
  rw [xint,show x a + (x t - x a) = x t by abel] at pair
  exact single (state t ht) pair
end closedGraph

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω)
abbrev L1Modes := Lp (Velocity d) 1 M.μ

/-- A native H-coordinate and its physical L¹ Fourier coefficients at Sobolev order r. -/
def graph (r : ℝ) : Submodule ℝ (H M × L1Modes M) where
  carrier := {p | ⇑p.2 =ᵐ[M.μ] coefficients M r p.1}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (E:=Velocity d) (p:=1) (μ:=M.μ),
      Lp.coeFn_zero (E:=Velocity d) (p:=2) (μ:=M.μ)] with ξ h₁ h₂
    change (0 : L1Modes M) ξ = M.m ξ ^ (-r/2) • (0 : Field M) ξ
    rw [h₁,h₂]; exact (smul_zero _).symm
  add_mem' {p q} hp hq := by
    filter_upwards [hp,hq,Lp.coeFn_add p.2 q.2,Lp.coeFn_add p.1.val q.1.val] with ξ h₁ h₂ h₃ h₄
    change (p.2+q.2) ξ = M.m ξ ^ (-r/2) • (p.1.val+q.1.val) ξ
    rw [h₃,h₄]
    change p.2 ξ + q.2 ξ = _ • (p.1.val ξ + q.1.val ξ)
    rw [smul_add,h₁,h₂]; rfl
  smul_mem' c p hp := by
    filter_upwards [hp,Lp.coeFn_smul c p.2,Lp.coeFn_smul c p.1.val] with ξ h₁ h₂ h₃
    change (c • p.2) ξ = M.m ξ^(-r/2) • (c • p.1.val) ξ
    rw [h₂,h₃]
    change c • p.2 ξ = _
    rw [h₁]
    exact smul_comm _ _ _

theorem closed (r : ℝ) : IsClosed ((graph M r) : Set (H M × L1Modes M)) := by
  apply IsSeqClosed.isClosed
  intro u x hu hx
  have hH : Tendsto (fun n => (u n).1.val) atTop (𝓝 x.1.val) :=
    (solenoidal M).subtypeL.continuous.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hx)
  obtain ⟨φ,hφ,hH⟩ := (tendstoInMeasure_of_tendsto_Lp hH).exists_seq_tendsto_ae
  have hL : Tendsto (fun n => (u (φ n)).2) atTop (𝓝 x.2) :=
    (continuous_snd.continuousAt.tendsto.comp hx).comp hφ.tendsto_atTop
  obtain ⟨ψ,hψ,hL⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have good : ∀ᵐ ξ ∂M.μ, ∀ n : ℕ, (u (φ (ψ n))).2 ξ = coefficients M r (u (φ (ψ n))).1 ξ :=
    ae_all_iff.mpr fun n => hu (φ (ψ n))
  filter_upwards [good,hH,hL] with ξ he hh hl
  have scaled := (hh.comp hψ.tendsto_atTop).const_smul (M.m ξ ^ (-r/2))
  exact tendsto_nhds_unique hl (scaled.congr fun n => (he n).symm)

theorem graph_single (r : ℝ) {v : H M} {f g : L1Modes M}
    (hf : (v,f) ∈ graph M r) (hg : (v,g) ∈ graph M r) : f=g := by
  change ⇑f =ᵐ[M.μ] coefficients M r v at hf
  change ⇑g =ᵐ[M.μ] coefficients M r v at hg
  exact Lp.ext (hf.trans hg.symm)

private theorem everywhere {X : Type*} [MetricSpace X] {C : Set X} (cC : IsClosed C) (ne : C.Nonempty)
    {a b : ℝ} (hab : a < b) (f : ℝ → X) (cf : ContinuousOn f (Icc a b))
    (hf : ∀ᵐ t ∂volume.restrict (Icc a b), f t ∈ C) : ∀ t ∈ Icc a b, f t ∈ C := by
  have he : (fun t => Metric.infDist (f t) C) =ᵐ[volume.restrict (Icc a b)] (fun _ => 0) :=
    hf.mono fun _ h => Metric.infDist_zero_of_mem h
  have eq := Measure.eqOn_of_ae_eq (μ:=volume) he
    ((Metric.continuous_infDist_pt C).comp_continuousOn cf) continuousOn_const (by rw [interior_Icc,closure_Ioo hab.ne])
  exact fun _ ht => (cC.mem_iff_infDist_zero ne).mpr (eq ht)

/-- Strong temporal evolution of the actual physical Fourier velocity in L¹.
Only an almost-everywhere identification of the continuous physical rate with the
native Bochner derivative is needed. The closed graph propagates it to every time. -/
theorem physicalTime (b : Bool) {δ T ν : ℝ} (hd : 0 ≤ δ) (hlt : δ < T) (hT : 0 < T) (hν : 0 < ν)
    (B : H M →L[ℝ] H M →L[ℝ] H M) (p : Slab M T) (sol : solves M b (-B) hT hν p)
    (s : ℝ) (u : ℝ → H M) (cu : ContinuousOn u (Icc δ T)) (hu : u =ᵐ[volume.restrict (Icc δ T)] p.1.2.1)
    (F R : ℝ → L1Modes M) (cR : ContinuousOn R (Icc δ T))
    (v : ∀ t ∈ Icc δ T, ⇑(F t) =ᵐ[M.μ] coefficients M s (trace M hT p t))
    (r : ∀ᵐ t ∂volume.restrict (Icc δ T), ⇑(R t) =ᵐ[M.μ] coefficients M (s-1) (p.1.2.2 t)) :
    ∀ t ∈ Icc δ T, HasDerivWithinAt F (R t) (Icc δ T) t := by
  let G := graph M (s-1)
  let dx t := CriticalTimeRegularity.rate M b B ν (u t)
  have cd : ContinuousOn dx (Icc δ T) := (CriticalTimeRegularity.rate_cont M b B ν).comp_continuousOn cu
  have rate : ∀ᵐ t ∂volume.restrict (Icc δ T), (dx t,R t) ∈ G := by
    have eq := ae_mono (Measure.restrict_mono (Icc_subset_Icc_left hd) le_rfl) ((solves_iff M b (-B) hT hν p).mp sol)
    filter_upwards [eq,hu,r] with t hs he hr
    change ⇑(R t) =ᵐ[M.μ] coefficients M (s-1) (CriticalTimeRegularity.rate M b B ν (u t))
    rw [he,show CriticalTimeRegularity.rate M b B ν (p.1.2.1 t) = p.1.2.2 t from (eq_sub_of_add_eq hs).symm]
    exact hr
  apply liftDerivative G (closed M (s-1)) (graph_single M (s-1)) hlt (fun t => J M (trace M hT p t)) dx F R cd cR
    (CriticalTimeRegularity.timeDerivOn M b hT hd hlt B hν p sol u cu hu)
  · intro t ht
    have e := adjacent_coefficients M (s-1) (trace M hT p t)
    rw [sub_add_cancel] at e
    exact (v t ht).trans e.symm
  · exact everywhere (closed M (s-1)) ⟨0,G.zero_mem⟩ hlt _ (cd.prodMk cR) rate

#print axioms physicalTime

#print axioms closed
#print axioms liftDerivative
end
end AttackOnStokes.Bridges.CriticalCoefficientTime
