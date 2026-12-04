import Spine.Bridges.O4PeriodicActionLift
import Spine.Bridges.O4PeriodicGlobalOrbit
import Spine.Bridges.CriticalClassicalSolution

/-! # O4: reverse readout of the actual homogeneous periodic graph

Every exact half-line hit restricts to a solved native Stokes slab.
The existing radial regularity theorems on solved slabs, not their
small-data global corollaries, supply the continuous all-order
physical Fourier families. Initial moments are recovered from the
actual coherent smooth datum. All physical L² Fourier coefficients,
including the zero mode, match the original graph observation.

This batch supplies spatially smooth velocity and pressure slices
and continuous Wiener moment curves on closed slabs. The subsequent
strong temporal momentum identity, joint spacetime smoothness, and
the full physical weak witness are separate receiving steps.

Source candidate only; no native compilation receipt.
-/
namespace AttackOnStokes.Bridges.O4PeriodicClassicalReadout

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open O4PeriodicHalfLine O4PeriodicDataTower WeakQFDimensional
open CriticalEndpoint CriticalVelocityIntegrability CriticalVelocityContinuity
open CriticalVelocityFamilies Mejor.Fourierman
open scoped ENNReal Interval Topology InnerProductSpace ContDiff BigOperators

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000

variable (q : ℕ)
local notation "G" => O4PeriodicHalfLine.model q
local notation "B" => SpatialFlux.Periodic.B q true
local notation "C" => CriticalDuhamel.Periodic.convection q true
local notation "s" => ((q:ℝ)/2)
abbrev Freq := Fin (q+2) → ℤ
abbrev Space := FourierTrace.Euclidean (q+2)
abbrev freq : Freq q → Space q := latticeFrequency
abbrev wave : Freq q → Velocity (q+2) := SpatialFlux.Periodic.k q

private theorem freq_sub (a b : Freq q) : freq q (a-b)=freq q a-freq q b := by
  ext i
  exact Int.cast_sub _ _

private theorem c_nonneg (ν : ℝ) : 0 ≤ CriticalDuhamel.Periodic.constant true ν := by
  unfold CriticalDuhamel.Periodic.constant
  positivity

private theorem cut_heat {S T : ℝ} (h : S≤T) (a : V q) :
    cut q h (WithLp.toLp 2 (a,0) : Window q T) =
      (WithLp.toLp 2 (a,0) : Window q S) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · rfl
  · apply Lp.ext
    have hm : volume.restrict (Icc 0 S) ≤ volume.restrict (Icc 0 T) :=
      Measure.restrict_mono_set _ (Icc_subset_Icc_right h)
    filter_upwards [cut_ae q h (WithLp.toLp 2 (a,0)),
      (Lp.coeFn_zero (E:=V q) (p:=2)
        (μ:=volume.restrict (Icc 0 T))).filter_mono (ae_mono hm),
      Lp.coeFn_zero (E:=V q) (p:=2) (μ:=volume.restrict (Icc 0 S))]
      with t h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃.symm)

/-- Restrict the exact original hit to an arbitrary positive horizon,
not merely to the cofinal integer sequence. -/
theorem window_hit {T ν : ℝ} (hT : 0<T) (hν : 0<ν)
    (a : V q) (x : Coordinate q)
    (hit : criticalDuhamelGraph (O4PeriodicGraph.product q hν) x =
      O4PeriodicGraph.heat q a) :
    criticalDuhamelGraph (O4PeriodicGraph.windowProduct q hT hν)
      (restriction q T x) = WithLp.toLp 2 (a,0) := by
  let n := ⌊T⌋₊
  have ht : T≤horizon n := (Nat.lt_floor_add_one T).le
  have h := congrArg (cut q ht) (O4PeriodicAtlas.hit_on_window q hν hit n)
  change cut q ht (restriction q (horizon n) x -
    O4PeriodicGraph.windowProduct q (horizon_pos n) hν
      (restriction q (horizon n) x) (restriction q (horizon n) x)) =
    cut q ht (WithLp.toLp 2 (a,0)) at h
  rw [map_sub,O4PeriodicGraph.windowProduct_eq,cut_duhamel q hT ht hν] at h
  simp only [cut_restriction,cut_heat] at h
  simpa only [criticalDuhamelGraph,O4PeriodicGraph.windowProduct_eq] using h

/-- An exact hit is a genuine solved native nonlinear slab, with
literal initial trace, signed convection, and the same velocity. -/
theorem GGH_PERIODIC_HIT_SOLVES_SLAB {T ν : ℝ} (hT : 0<T) (hν : 0<ν)
    (a : V q) (x : Coordinate q)
    (hit : criticalDuhamelGraph (O4PeriodicGraph.product q hν) x =
      O4PeriodicGraph.heat q a) :
    let z := GraphData.solve G false hT hν (restriction q T x)
    z.val.1=a ∧ CriticalEndpoint.solves G false (-B) hT hν z ∧
      EqOn (CriticalEndpoint.trace G hT z) (O4PeriodicAtlas.velocity q hν x) (Icc 0 T) := by
  let w := restriction q T x
  let z := GraphData.solve G false hT hν w
  let Q := O4PeriodicGraph.windowProduct q hT hν
  have h := window_hit q hT hν a x hit
  have hzero : (Q w w).fst=0 := by
    change (O4PeriodicGraph.windowProduct q hT hν w w).fst=0
    rw [O4PeriodicGraph.windowProduct_eq]
    exact RetardedResponse.initial G (CriticalDuhamel.Periodic.embedding q true hT hν)
      (c_nonneg q ν) C (-NormalizedResponse.scale ν) w w
  have hi := congrArg (fun y : Window q T => y.fst) h
  change w.fst-(Q w w).fst=a at hi
  rw [hzero,sub_zero] at hi
  have hf := congrArg (fun y : Window q T => y.snd) h
  change w.snd-(Q w w).snd=0 at hf
  have he : w.snd=(Q w w).snd := sub_eq_zero.mp hf
  have ec := GraphData.data_eq G false hT hν w
  refine ⟨(congrArg Prod.fst (graphEquiv_apply G false hT hν z)).symm.trans
    ((congrArg Prod.fst ec).trans hi),?_,?_⟩
  · have e := congrArg Prod.snd ec
    have fe := window_force_ae q hT hν w w
    rw [← O4PeriodicGraph.windowProduct_eq q hT hν w w] at fe
    change ((Q w w).snd : ℝ → V q) =ᵐ[volume.restrict (Icc 0 T)]
      fun t => (-NormalizedResponse.scale ν) • C
        (GraphData.mid G (b:=false) (hT:=hT) (hν:=hν) w t)
        (GraphData.mid G (b:=false) (hT:=hT) (hν:=hν) w t) at fe
    rw [← he] at fe
    change ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (graphEquiv G false hT hν z).2 t =
        (-B) (CriticalEndpoint.mid G z t) (CriticalEndpoint.mid G z t)
    rw [e]
    filter_upwards [Lp.coeFn_smul (Real.sqrt ν) w.snd,fe] with t ht ht'
    rw [ht,ht',smul_smul]
    have hn : Real.sqrt ν * (-NormalizedResponse.scale ν) = -1 := by
      unfold NormalizedResponse.scale
      rw [mul_neg,mul_inv_cancel₀ (Real.sqrt_pos.mpr hν).ne']
    rw [hn,neg_one_smul,O6PeriodicGraphLift.convection_diagonal] <;> rfl
  · intro t ht
    exact (O4PeriodicAtlas.velocity_on_window q hT hν x ht).symm

/-- Full lattice velocity of the actual global Stokes observation. -/
def profile {ν : ℝ} (hν : 0<ν) (x : Coordinate q) (t : ℝ) : Freq q → Velocity (q+2) :=
  zeroExtend (coefficients G s (O4PeriodicAtlas.velocity q hν x t))

theorem profile_mem {ν : ℝ} (hν : 0<ν) (x : Coordinate q) (t : ℝ) :
    MemLp (profile q hν x t) 2 Measure.count := by
  apply (memLp_two_iff_integrable_sq_norm (measurable_of_countable _).aestronglyMeasurable).mpr
  apply integrable_full_lattice _ (by simp [profile,zeroExtend])
  have hi := FluxNorm.raw_mem G (r:=s) (by positivity) (O4PeriodicAtlas.velocity q hν x t)
  exact ((memLp_two_iff_integrable_sq_norm hi.1).mp hi).congr
    (.of_forall fun k => by simp [profile,zeroExtend,k.property])

/-- All observed physical Haar coefficients are the original profile,
including its constant mode. No alternative trajectory is selected. -/
theorem profile_observe {ν : ℝ} (hν : 0<ν) (x : Coordinate q) (t : ℝ) (k : Freq q) :
    torusFourier (q+2) (O4PeriodicWeakLift.observe q hν x t) k =
      profile q hν x t k := by
  have h := O6PeriodicEnergyReadout.decodeL2_matches q s (by positivity)
    (O4PeriodicAtlas.velocity q hν x t)
  by_cases hk : k=0
  · subst k
    simpa [profile,zeroExtend] using h.1
  · simpa only [profile,zeroExtend,dif_neg hk,O6PeriodicGraphLift.modeRead_apply] using h.2 ⟨k,hk⟩

private theorem uniform_families {ν T δ : ℝ} (hν : 0<ν) (x : Coordinate q)
    (hu : ∀ j, CriticalPositiveContinuity.Uniform (CriticalMetric.physical G false) j
      (O4PeriodicAtlas.velocity q hν x) δ T) (j : ℕ) :
    UniformL1 Measure.count δ T (fun t k => (1+‖freq q k‖)^j • profile q hν x t k) := by
  obtain ⟨v,A,hv,rep⟩ := CriticalVelocityFamilies.full
    (CriticalVelocityContinuity.periodic_sub true _ hu s (by positivity) j)
  refine ⟨v,A,hv,fun t => ⟨(rep t).1,?_⟩⟩
  apply (rep t).2.trans
  apply Filter.Eventually.of_forall
  intro k
  by_cases hk : k=0 <;> simp [profile,zeroExtend,hk]

/-- Every graph-admitted velocity has continuous all-order Wiener
moments on compact positive slabs. No small-data premise. -/
theorem positive_families {ν δ T : ℝ} (hν : 0<ν) (hd : 0<δ) (hlt : δ<T)
    (a : V q) (x : Coordinate q)
    (hit : criticalDuhamelGraph (O4PeriodicGraph.product q hν) x =
      O4PeriodicGraph.heat q a) (j : ℕ) :
    UniformL1 Measure.count δ T (fun t k => (1+‖freq q k‖)^j • profile q hν x t k) := by
  let hT := hd.trans hlt
  let z := GraphData.solve G false hT hν (restriction q T x)
  obtain ⟨_,sol,agree⟩ := GGH_PERIODIC_HIT_SOLVES_SLAB q hT hν a x hit
  apply uniform_families q hν x _ j
  intro m
  have h := CriticalPositiveContinuity.periodic_slab q true hT hν z sol hd hlt.le m
  obtain ⟨w,A,cw,rep⟩ := h
  refine ⟨w,A,cw,fun t => ⟨(rep t).1,?_⟩⟩
  rw [← agree (Icc_subset_Icc_left hd.le t.property)]
  exact (rep t).2

/-- The extra high-order factor at time zero is exactly one more
level of the native coherent datum tower. -/
theorem initial_moments (a : DataTower q) (j : ℕ) :
    MemLp (fun k : FourierTrace.Lattice (q+2) =>
      (CriticalMetric.physical G false).ρ k^j •
        CriticalSmoothingTrace.modes (a.val 0) k) 2 G.μ := by
  apply (Lp.memLp (a.val (j+1)).val).congr
  apply Filter.Eventually.of_forall
  intro k
  symm
  let r := Real.sqrt (G.m k)
  have hp : 0<r := Real.sqrt_pos.mpr (zero_lt_one.trans_le (G.one_le k))
  have hr : (CriticalMetric.physical G false).ρ k=r := by
    simp [r,CriticalMetric.physical,StokesSpectrum.wave,StokesSpectrum.shift]
  rw [hr,CriticalSmoothingTrace.modes,O4PeriodicGlobalOrbit.tower_point q a (j+1) k]
  change r^j • (r • ((r⁻¹)^(j+1) • (a.val (j+1)).val k)) = _
  rw [smul_smul,smul_smul]
  have h : r^j*r*(r⁻¹)^(j+1)=1 := by
    rw [← pow_succ,← mul_pow,mul_inv_cancel₀ hp.ne',one_pow]
  rw [h,one_smul]

/-- All continuous physical Wiener moment curves extend to time zero
for every admitted smooth datum, irrespective of its critical size. -/
theorem GGH_PERIODIC_HIT_CLOSED_FAMILIES {ν T : ℝ} (hν : 0<ν) (hT : 0<T)
    (a : DataTower q) (x : Coordinate q)
    (hit : criticalDuhamelGraph (O4PeriodicGraph.product q hν) x =
      O4PeriodicGraph.heat q (a.val 0)) (j : ℕ) :
    UniformL1 Measure.count 0 T (fun t k => (1+‖freq q k‖)^j • profile q hν x t k) := by
  let z := GraphData.solve G false hT hν (restriction q T x)
  obtain ⟨hi,sol,agree⟩ := GGH_PERIODIC_HIT_SOLVES_SLAB q hT hν (a.val 0) x hit
  apply uniform_families q hν x _ j
  apply CriticalPositiveContinuity.of_initial_orders G false B (CriticalMetric.physical G false)
    (CriticalRadialContinuity.periodic q true) hT hν z sol _ agree
  intro m
  rw [hi]
  exact initial_moments q a m

theorem profile_moments {ν : ℝ} (hν : 0<ν)
    (a : DataTower q) (x : Coordinate q)
    (hit : criticalDuhamelGraph (O4PeriodicGraph.product q hν) x =
      O4PeriodicGraph.heat q (a.val 0)) {t : ℝ} (ht : 0≤t) (j : ℕ) :
    Integrable (fun k : Freq q => (1+‖freq q k‖)^j * ‖profile q hν x t k‖) Measure.count := by
  let T := t+1
  have hT : 0<T := by dsimp [T]; linarith
  have htT : t∈Icc 0 T := ⟨ht,by dsimp [T]; linarith⟩
  obtain ⟨w,_,_,hw⟩ := GGH_PERIODIC_HIT_CLOSED_FAMILIES q hν hT a x hit j
  apply (L1.integrable_coeFn (w ⟨t,htT⟩)).norm.congr
  filter_upwards [(hw ⟨t,htT⟩).2] with k hk
  rw [hk,norm_smul,Real.norm_of_nonneg (by positivity)]

def velocityField {ν : ℝ} (hν : 0<ν) (x : Coordinate q) (t : ℝ) (y : Space q) :
    Velocity (q+2) := fouriermanSynthesis Measure.count (freq q) (profile q hν x t) y

def pressureField {ν : ℝ} (hν : 0<ν) (x : Coordinate q) (t : ℝ) (y : Space q) : ℂ :=
  fouriermanSynthesis Measure.count (freq q)
    (CriticalTracePressure.modes Measure.count (wave q) (profile q hν x t)) y

/-- Spatially smooth physical velocity and pressure at each original
time, with no small-data restriction and with the original trace.
Joint time smoothness requires the next momentum-evolution bridge. -/
theorem GGH_PERIODIC_HIT_SPATIAL_SMOOTH {ν : ℝ} (hν : 0<ν)
    (a : DataTower q) (x : Coordinate q)
    (hit : criticalDuhamelGraph (O4PeriodicGraph.product q hν) x =
      O4PeriodicGraph.heat q (a.val 0)) {t : ℝ} (ht : 0≤t) :
    ContDiff ℝ ∞ (velocityField q hν x t) ∧ ContDiff ℝ ∞ (pressureField q hν x t) := by
  constructor
  · exact CriticalSpatialSynthesis.smooth Measure.count (freq q)
      CriticalSpatialSynthesis.lattice_embedding _ (profile_moments q hν a x hit ht)
  · have h := CriticalTracePressure.smooth Measure.count (freq q)
      CriticalSpatialSynthesis.lattice_embedding (freq_sub q) (wave q)
      (measurable_of_countable _) (profile q hν x t) (profile_mem q hν x t)
      (profile_moments q hν a x hit ht) 0
    simpa only [pressureField,sub_zero] using h

theorem profile_initial {ν : ℝ} (hν : 0<ν) (a : DataTower q) (x : Coordinate q)
    (hit : criticalDuhamelGraph (O4PeriodicGraph.product q hν) x =
      O4PeriodicGraph.heat q (a.val 0)) :
    ∀ k : Freq q, ∀ i : Fin (q+2),
      profile q hν x 0 k i=ModifiedNSE.Physical.coeff (decodeTower q a).val k i := by
  have hi := (GGH_PERIODIC_HIT_SOLVES_SLAB q zero_lt_one hν (a.val 0) x hit).1
  have ha : x.fst=a.val 0 :=
    (congrArg Prod.fst (GraphData.data_eq G false zero_lt_one hν (restriction q 1 x))).symm.trans
      ((congrArg Prod.fst (graphEquiv_apply G false zero_lt_one hν
        (GraphData.solve G false zero_lt_one hν (restriction q 1 x)))).trans hi)
  intro k i
  rw [profile,O4PeriodicAtlas.velocity_initial,show O4PeriodicGraph.trace q x=x.fst from rfl,ha,
    decodeTower_coeff]
  by_cases hk : k=0 <;> simp [zeroExtend,O4PeriodicPhysicalData.raw,O4PeriodicPhysicalData.order,hk]

#check @GGH_PERIODIC_HIT_SOLVES_SLAB
#check @GGH_PERIODIC_HIT_CLOSED_FAMILIES
#check @GGH_PERIODIC_HIT_SPATIAL_SMOOTH
#check @profile_initial
#check @profile_observe

end
end AttackOnStokes.Bridges.O4PeriodicClassicalReadout
