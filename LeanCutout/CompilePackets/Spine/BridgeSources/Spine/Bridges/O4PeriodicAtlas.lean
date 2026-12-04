import Spine.Bridges.O4PeriodicGraph
import Spine.Bridges.DimensionalGGHMMSM
import Spine.Bridges.M4_1T_Native

/-! # O4: exact periodic half-line trace and local critical atlas

All coordinates are those of the native homogeneous periodic Stokes
graph in dimension q+2. The half-line velocity below is the continuous
critical Fourier trace of the physical Stokes inverse. It is not a new
weak solution or a physical-space regularity predicate.

The critical Banach chart is constructed using the two-sided half-line
response, not postulated. The smooth Fréchet tower, physical L² readout,
smooth-reference density, and weak-path lifting are separate O4 tasks.
This source is a work candidate, not an execution receipt.
-/
namespace AttackOnStokes.Bridges.O4PeriodicAtlas

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open O4PeriodicHalfLine
open scoped ENNReal Interval Topology ContDiff InnerProductSpace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1600000

variable (q : ℕ)

private abbrev Force := StrongMeasureman.GlobalForcing.HalfLine (V q)

/-- The normalized-force pair is the global Hilbert coordinate; the
physical unnormalized force is obtained by multiplication by √ν. -/
def coordinates : Coordinate q ≃L[ℝ] V q × Force q :=
  WithLp.prodContinuousLinearEquiv 2 ℝ (V q) (Force q)

/-- The signed native quadratic operator has zero trace. Undo its sign
to obtain its normalized projected forcing coordinate. -/
def forcing {ν : ℝ} (hν : 0 < ν) :
    Coordinate q →L[ℝ] Coordinate q →L[ℝ] Force q :=
  let p := (ContinuousLinearMap.snd ℝ (V q) (Force q)).comp
    (coordinates q).toContinuousLinearMap
  (ContinuousLinearMap.compL ℝ (Coordinate q) (Coordinate q) (Force q) (-p)).comp
    (O4PeriodicGraph.product q hν)

theorem signed_eq {ν : ℝ} (hν : 0 < ν) (u v : Coordinate q) :
    M4_2.signedDuhamel (coordinates q) (forcing q hν) u v =
      O4PeriodicGraph.product q hν u v := by
  apply (coordinates q).injective
  rw [M4_2.signedDuhamel_forcing]
  apply Prod.ext
  · change 0 = (O4PeriodicGraph.product q hν u v).fst
    exact ((O4PeriodicGraph.stokesData q hν).circle_trace u v).symm
  · change -(-(O4PeriodicGraph.product q hν u v).snd) =
      (O4PeriodicGraph.product q hν u v).snd
    exact neg_neg _

private theorem linear_laws {ν : ℝ} (hν : 0 < ν) (u v : Coordinate q) :
    M4_2.differential (O4PeriodicGraph.product q hν) u (response q hν u v) = v ∧
    response q hν u (M4_2.differential (O4PeriodicGraph.product q hν) u v) = v :=
  ⟨(O4PeriodicGraph.GGH_PERIODIC_HALF_LINE_INVERSE q hν u).1 v,
   (O4PeriodicGraph.GGH_PERIODIC_HALF_LINE_INVERSE q hν u).2 v⟩

/-- The actual global derivative and its constructed bounded inverse. -/
def linearEquiv {ν : ℝ} (hν : 0 < ν) (u : Coordinate q) :
    Coordinate q ≃L[ℝ] Coordinate q where
  toFun := M4_2.differential (O4PeriodicGraph.product q hν) u
  invFun := response q hν u
  map_add' := (M4_2.differential (O4PeriodicGraph.product q hν) u).map_add
  map_smul' := (M4_2.differential (O4PeriodicGraph.product q hν) u).map_smul
  left_inv v := (linear_laws q hν u v).2
  right_inv v := (linear_laws q hν u v).1
  continuous_toFun := (M4_2.differential (O4PeriodicGraph.product q hν) u).continuous
  continuous_invFun := (response q hν u).continuous

/-- Instantiate the native Banach atlas. The force here is normalized
exactly as in O4PeriodicGraph; no new model of the nonlinearity. -/
def level {ν : ℝ} (hν : 0 < ν) :
    SobolevChart.Level (V q) (Force q) (Coordinate q) where
  S := coordinates q
  B := forcing q hν
  L := linearEquiv q hν
  differential u v := by
    change v - (O4PeriodicGraph.product q hν u v + O4PeriodicGraph.product q hν v u) =
      v - (M4_2.signedDuhamel (coordinates q) (forcing q hν) u v +
        M4_2.signedDuhamel (coordinates q) (forcing q hν) v u)
    simp only [signed_eq]

abbrev admitted {ν : ℝ} (hν : 0 < ν) : Set (V q) := (level q hν).admitted
abbrev chart {ν : ℝ} (hν : 0 < ν) : V q → Coordinate q :=
  (level q hν).sectionMap
abbrev tangent {ν : ℝ} (hν : 0 < ν) (a : V q) : V q →L[ℝ] Coordinate q :=
  (level q hν).response a

theorem graph_eq {ν : ℝ} (hν : 0 < ν) (u : Coordinate q) :
    (level q hν).graph u = criticalDuhamelGraph (O4PeriodicGraph.product q hν) u := by
  change u - M4_2.signedDuhamel (coordinates q) (forcing q hν) u u =
    u - O4PeriodicGraph.product q hν u u
  rw [signed_eq]

theorem admitted_iff {ν : ℝ} (hν : 0 < ν) (a : V q) :
    a ∈ admitted q hν ↔ GGHGraphRegular (O4PeriodicGraph.product q hν)
      (O4PeriodicGraph.heat q) a := by
  change (∃ u, (level q hν).graph u = (level q hν).heat a) ↔ _
  unfold GGHGraphRegular
  simp only [graph_eq] <;> rfl

theorem open_admitted {ν : ℝ} (hν : 0 < ν) : IsOpen (admitted q hν) :=
  (level q hν).openAdmitted

theorem chart_hit {ν : ℝ} (hν : 0 < ν) {a : V q} (ha : a ∈ admitted q hν) :
    criticalDuhamelGraph (O4PeriodicGraph.product q hν) (chart q hν a) =
      O4PeriodicGraph.heat q a := by
  rw [← graph_eq q hν]
  exact (level q hν).hit ha

theorem chart_trace {ν : ℝ} (hν : 0 < ν) {a : V q} (ha : a ∈ admitted q hν) :
    O4PeriodicGraph.trace q (chart q hν a) = a :=
  (PhysicalGraph.exactHit (coordinates q) (forcing q hν) ((level q hν).hit ha)).1

/-- Actual derivative of the selected global solution chart on its
open critical domain. The local smoothness is a theorem, not an input. -/
theorem GGH_PERIODIC_HALF_LINE_LOCAL_ATLAS {ν : ℝ} (hν : 0 < ν) :
    IsOpen (admitted q hν) ∧
    ∀ a ∈ admitted q hν,
      ContDiffAt ℝ ∞ (chart q hν) a ∧
      HasFDerivAt (chart q hν) (tangent q hν a) a ∧
      O4PeriodicGraph.trace q (chart q hν a) = a ∧
      ∀ h : V q, O4PeriodicGraph.trace q (tangent q hν a h) = h := by
  refine ⟨open_admitted q hν, ?_⟩
  intro a ha
  have hc := (level q hν).localSection ha
  exact ⟨hc.2.1,hc.2.2,chart_trace q hν ha,
    (level q hν).trace_response a⟩

theorem chart_continuous {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (chart q hν) (admitted q hν) := by
  intro a ha
  exact ((level q hν).localSection ha).2.1.continuousAt.continuousWithinAt

/-- Sectionwise topology is inherited from the real Hilbert coordinates.
The inverse is the original trace, not an invented retraction. -/
def sectionEquiv {ν : ℝ} (hν : 0 < ν) (s : Set (V q)) (hs : s ⊆ admitted q hν) :
    s ≃ₜ (chart q hν '' s) :=
  DimensionalGGHMMSM.imageHomeomorph (chart q hν) (O4PeriodicGraph.trace q)
    s ((chart_continuous q hν).mono hs) (O4PeriodicGraph.trace q).continuous
    (fun _ ha => chart_trace q hν (hs ha))

theorem section_exact {ν : ℝ} (hν : 0 < ν) (s : Set (V q))
    (hs : s ⊆ admitted q hν) (u : Coordinate q) :
    u ∈ chart q hν '' s ↔
      ∃ a ∈ s, criticalDuhamelGraph (O4PeriodicGraph.product q hν) u =
        O4PeriodicGraph.heat q a := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,ha,chart_hit q hν (hs ha)⟩
  · rintro ⟨a,ha,hit⟩
    exact ⟨a,ha,O4PeriodicGraph.graph_injective q hν
      ((chart_hit q hν (hs ha)).trans hit.symm)⟩

/-- The selected derivative is exactly the constructed global response
applied to the heat lift, including its initial trace. -/
theorem tangent_eq {ν : ℝ} (hν : 0 < ν) (a : V q) :
    tangent q hν a = (response q hν (chart q hν a)).comp (O4PeriodicGraph.heat q) := by
  ext h
  rfl

/-- The full critical tangent range is closed. Smooth tangent density,
when the prescribed smooth data core is dense, follows from the same
native M6.2 projector rather than from a new completion hypothesis. -/
theorem tangent_range {ν : ℝ} (hν : 0 < ν) (a : V q) (S : Set (V q))
    (dense : Dense S) :
    closure (tangent q hν a '' S) = range (tangent q hν a) ∧
      IsClosed (range (tangent q hν a)) := by
  rw [tangent_eq]
  have h := M6_2.ofStokesResponse (O4PeriodicGraph.stokesData q hν)
    (chart q hν a) (response q hν (chart q hν a))
    (O4PeriodicGraph.GGH_PERIODIC_HALF_LINE_INVERSE q hν (chart q hν a)).1 S dense
  exact ⟨h.1.2.1,h.2.1⟩

/-- Strict representatives have exactly the graph-admitted traces
once the native smooth reference density has been supplied. -/
theorem strict_iff_admitted {ν : ℝ} (hν : 0 < ν)
    (smoothData : V q → Prop) (smoothRef : Coordinate q → Prop)
    (dense : GGHSmoothReferenceDense (O4PeriodicGraph.trace q) smoothData smoothRef)
    (a : V q) :
    a ∈ admitted q hν ↔
      ∃ w : GGHRegularRepresentative (O4PeriodicGraph.product q hν)
        (O4PeriodicGraph.heat q) (O4PeriodicGraph.trace q) smoothData smoothRef,
          w.readout = a := by
  rw [admitted_iff]
  constructor
  · intro ha
    obtain ⟨w,hw⟩ := GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY
      (O4PeriodicGraph.product q hν) (O4PeriodicGraph.heat q)
      (O4PeriodicGraph.trace q) smoothData smoothRef dense
      (fun _ u _ => ⟨response q hν u,
        (O4PeriodicGraph.GGH_PERIODIC_HALF_LINE_INVERSE q hν u).1,
        (O4PeriodicGraph.GGH_PERIODIC_HALF_LINE_INVERSE q hν u).2⟩)
      ⟨a,ha⟩
    exact ⟨w,congrArg Subtype.val hw⟩
  · rintro ⟨w,hw⟩
    rw [← hw]
    exact GGH_REGULAR_REPRESENTATION_SOUND (O4PeriodicGraph.product q hν)
      (O4PeriodicGraph.heat q) (O4PeriodicGraph.trace q) smoothData smoothRef w

/-- Continuous critical velocity readout on an arbitrary positive finite
window, using the existing Stokes inverse from its true coordinates. -/
def windowVelocity {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (x : Coordinate q) : ℝ → V q :=
  StokesEvaluation.trace (scale (model q)) hT
    (GraphData.solve (model q) false hT hν (restriction q T x))

theorem windowVelocity_cont {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (x : Coordinate q) : ContinuousOn (windowVelocity q hT hν x) (Icc 0 T) :=
  StokesEvaluation.trace_cont _ _ _

private theorem slab_le_half {T : ℝ} :
    volume.restrict (Icc 0 T) ≤ volume.restrict (Ici (0 : ℝ)) :=
  Measure.restrict_mono_set _ (fun _ h => h.1)

theorem windowVelocity_agree {S T ν t : ℝ} (hS : 0 < S) (hT : 0 < T)
    (hν : 0 < ν) (x : Coordinate q) (htS : t ∈ Icc 0 S) (htT : t ∈ Icc 0 T) :
    windowVelocity q hS hν x t = windowVelocity q hT hν x t := by
  let M := model q
  let u := GraphData.solve M false hS hν (restriction q S x)
  let v := GraphData.solve M false hT hν (restriction q T x)
  have eu := GraphData.data_eq M false hS hν (restriction q S x)
  have ev := GraphData.data_eq M false hT hν (restriction q T x)
  have au : u.1.1 = x.fst :=
    (congrArg Prod.fst (graphEquiv_apply M false hS hν u)).symm.trans (congrArg Prod.fst eu)
  have av : v.1.1 = x.fst :=
    (congrArg Prod.fst (graphEquiv_apply M false hT hν v)).symm.trans (congrArg Prod.fst ev)
  have fu : (graphEquiv M false hS hν u).2 = Real.sqrt ν • (restriction q S x).snd :=
    congrArg Prod.snd eu
  have fv : (graphEquiv M false hT hν v).2 = Real.sqrt ν • (restriction q T x).snd :=
    congrArg Prod.snd ev
  have leS : volume.restrict (Icc 0 t) ≤ volume.restrict (Icc 0 S) :=
    Measure.restrict_mono_set _ (Icc_subset_Icc_right htS.2)
  have leT : volume.restrict (Icc 0 t) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono_set _ (Icc_subset_Icc_right htT.2)
  have eq : ((graphEquiv M false hS hν u).2 : ℝ → V q)
      =ᵐ[volume.restrict (Icc 0 t)] (graphEquiv M false hT hν v).2 := by
    rw [fu,fv]
    filter_upwards [
      (Lp.coeFn_smul (Real.sqrt ν) (restriction q S x).snd).filter_mono (ae_mono leS),
      (Lp.coeFn_smul (Real.sqrt ν) (restriction q T x).snd).filter_mono (ae_mono leT),
      (restriction_ae q S x).filter_mono (ae_mono leS),
      (restriction_ae q T x).filter_mono (ae_mono leT)]
      with r a b c e
    exact a.trans ((congrArg (fun z : V q => Real.sqrt ν • z) (c.trans e.symm)).trans b.symm)
  exact StokesCausality.equal_history M false hS hT hν u v
    (au.trans av.symm) eq ⟨htS.1,le_rfl⟩ htS.2 htT.2

/-- One canonical half-line trace, using a cofinal integer horizon at
each time. Values agree on every window including the endpoints. -/
def velocity {ν : ℝ} (hν : 0 < ν) (x : Coordinate q) (t : ℝ) : V q :=
  windowVelocity q (horizon_pos ⌊t⌋₊) hν x t

theorem velocity_on_window {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (x : Coordinate q) :
    EqOn (velocity q hν x) (windowVelocity q hT hν x) (Icc 0 T) := by
  intro t ht
  exact windowVelocity_agree q (horizon_pos ⌊t⌋₊) hT hν x
    ⟨ht.1,(Nat.lt_floor_add_one t).le⟩ ht

theorem velocity_cont {ν : ℝ} (hν : 0 < ν) (x : Coordinate q) :
    ContinuousOn (velocity q hν x) (Ici 0) := by
  intro t ht
  let T := t+1
  have hT : 0 < T := by dsimp [T]; linarith
  have hlt : t < T := by dsimp [T]; linarith
  have hc := (windowVelocity_cont q hT hν x).congr
    (velocity_on_window q hT hν x)
  apply (hc t ⟨ht,hlt.le⟩).mono_of_mem_nhdsWithin
  have hn : Iio T ∈ 𝓝[Ici (0 : ℝ)] t :=
    nhdsWithin_le_nhds (Iio_mem_nhds hlt)
  filter_upwards [self_mem_nhdsWithin,hn] with r hr hR
  exact ⟨hr,hR.le⟩

theorem velocity_initial {ν : ℝ} (hν : 0 < ν) (x : Coordinate q) :
    velocity q hν x 0 = O4PeriodicGraph.trace q x := by
  have hT : 0 < (1 : ℝ) := zero_lt_one
  have e := velocity_on_window q hT hν x (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  rw [e]
  let M := model q
  let u := GraphData.solve M false hT hν (restriction q 1 x)
  have hp := StokesEvaluation.trace_primitive (scale M) hT u 0 ⟨le_rfl,zero_le_one⟩
  have ha : u.1.1 = x.fst :=
    (congrArg Prod.fst (graphEquiv_apply M false hT hν u)).symm.trans
      (congrArg Prod.fst (GraphData.data_eq M false hT hν (restriction q 1 x)))
  apply StokesCausality.injective_embedding M
  change J M (StokesEvaluation.trace (scale M) hT u 0) = J M x.fst
  simpa only [ha,intervalIntegral.integral_same,add_zero] using hp

/-- Periodic spectral gap: the same energy bound holds on every window
and is independent of its length. -/
theorem windowVelocity_bound {T ν t : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (x : Coordinate q) (ht : t ∈ Icc 0 T) :
    ‖windowVelocity q hT hν x t‖ ≤ ‖x‖ := by
  let M := model q
  let z := restriction q T x
  let u := GraphData.solve M false hT hν z
  let p := StokesEvaluation.trace (scale M) hT u
  have B := StokesGap.estimate (spectrum M false)
    (PeriodicGraph.gap (d:=q+2) true) hν hT u p
    (StokesEvaluation.trace_primitive (scale M) hT u)
  have e := B.1 t ht
  change ‖p t‖^2 ≤ PeriodicGraph.gapFactor true *
    GraphInterpolation.graphEnergy M false hT hν u at e
  rw [GraphData.weighted M false hT hν z] at e
  have h : ‖p t‖^2 ≤ ‖z‖^2 := by
    simpa [PeriodicGraph.gapFactor] using e
  have hnorm : ‖p t‖ ≤ ‖z‖ :=
    le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg _) h
  exact hnorm.trans (restriction_bound q T x)

theorem velocity_bound {ν : ℝ} (hν : 0 < ν) (x : Coordinate q)
    {t : ℝ} (ht : 0 ≤ t) : ‖velocity q hν x t‖ ≤ ‖x‖ := by
  exact windowVelocity_bound q (horizon_pos ⌊t⌋₊) hν x
    ⟨ht,(Nat.lt_floor_add_one t).le⟩

/-- Bounded evaluation of the same continuous half-line trajectory.
No choice of a second velocity is involved. -/
def eval {ν : ℝ} (hν : 0 < ν) (t : ℝ) (ht : 0 ≤ t) :
    Coordinate q →L[ℝ] V q :=
  (StokesEvaluation.eval (scale (model q)) (horizon_pos ⌊t⌋₊) t
    ⟨ht,(Nat.lt_floor_add_one t).le⟩).comp
      ((GraphData.solve (model q) false (horizon_pos ⌊t⌋₊) hν).comp
        (restriction q (horizon ⌊t⌋₊)))

theorem eval_apply {ν : ℝ} (hν : 0 < ν) (t : ℝ) (ht : 0 ≤ t) (x : Coordinate q) :
    eval q hν t ht x = velocity q hν x t := rfl

theorem eval_bound {ν : ℝ} (hν : 0 < ν) (t : ℝ) (ht : 0 ≤ t) :
    ‖eval q hν t ht‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,eval_apply]
  exact velocity_bound q hν x ht

/-- Each exact global hit restricts to an exact hit of the registered
physical finite-window graph at the same original datum. -/
theorem hit_on_window {ν : ℝ} (hν : 0 < ν) {a : V q} {u : Coordinate q}
    (hit : criticalDuhamelGraph (O4PeriodicGraph.product q hν) u =
      O4PeriodicGraph.heat q a) (n : ℕ) :
    criticalDuhamelGraph (O4PeriodicGraph.windowProduct q (horizon_pos n) hν)
      (restriction q (horizon n) u) =
      WithLp.toLp 2 (a,0) := by
  have h := congrArg (restriction q (horizon n)) hit
  rw [criticalDuhamelGraph,map_sub,O4PeriodicGraph.product_restrict] at h
  change restriction q (horizon n) u -
      O4PeriodicGraph.windowProduct q (horizon_pos n) hν
        (restriction q (horizon n) u) (restriction q (horizon n) u) = _ at h
  have hz : restriction q (horizon n) (O4PeriodicGraph.heat q a) =
      WithLp.toLp 2 (a,0) := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · apply Lp.ext
      filter_upwards [restriction_ae q (horizon n) (O4PeriodicGraph.heat q a),
        (Lp.coeFn_zero (E:=V q) (p:=2)
          (μ:=volume.restrict (Ici (0:ℝ)))).filter_mono (ae_mono (slab_le_half (T:=horizon n))),
        Lp.coeFn_zero (E:=V q) (p:=2)
          (μ:=volume.restrict (Icc 0 (horizon n)))] with t h1 h2 h3
      exact h1.trans (h2.trans h3.symm)
  exact h.trans hz

#check @GGH_PERIODIC_HALF_LINE_LOCAL_ATLAS
#check @sectionEquiv
#check @strict_iff_admitted
#check @velocity_cont
#check @velocity_initial
#check @hit_on_window
#check @tangent_range
#check @eval_bound
end
end AttackOnStokes.Bridges.O4PeriodicAtlas
