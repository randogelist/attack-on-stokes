import StrongMeasuremanPhysicalHit
import MethbokeAddon.WeakFouriermanB.LocalClassicalUniqueness
import XRegular.Terminal

/-! Selection and overlap for the strict periodic atlas, using the original smooth readout. -/
namespace StrongMeasureman
open AttackOnStokes Set MeasureTheory
set_option backward.isDefEq.respectTransparency false

section
variable {A X S : Type*} [AddCommGroup A] [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {Q : X →L[ℝ] X →L[ℝ] X} {trace : X → A} {smoothData : A → Prop} {smoothRef : X → Prop}

/-- Graph values of the specified charts with a common bound on the product
of the response norm and the chart's calibrated quadratic constant. -/
def boundedCenters (charts : Set (GGHReferenceChart Q trace smoothData smoothRef)) (K : ℝ) : Set X :=
  {z | ∃ c ∈ charts, c.beta * ‖c.response‖ ≤ K ∧ criticalDuhamelGraph Q c.reference = z}

/-- A limit of uniformly controlled selected centers is itself admitted, even
when none of the centers coincides with the target heat datum. -/
theorem mem_atlasTraces_of_center_closure (heat : A → X)
    (charts : Set (GGHReferenceChart Q trace smoothData smoothRef)) (datum : S → A) (s : S)
    {K : ℝ} (hK : 0 ≤ K) (hc : heat (datum s) ∈ closure (boundedCenters charts K)) :
    s ∈ atlasTraces Q heat trace smoothData smoothRef charts datum := by
  let L := 4 * K + 1
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨z, ⟨c, hsel, hbound, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp hc L⁻¹ (inv_pos.mpr hL)
  apply (mem_atlasTraces_iff Q heat trace smoothData smoothRef charts datum s).mpr
  refine ⟨c, hsel, ?_⟩
  let d := heat (datum s) - criticalDuhamelGraph Q c.reference
  have hd : ‖d‖ < L⁻¹ := by simpa only [dist_eq_norm, d] using hz
  calc
    criticalResponseGauge c.beta ‖c.response d‖ ≤ 4 * c.beta * (‖c.response‖ * ‖d‖) :=
      mul_le_mul_of_nonneg_left (c.response.le_opNorm _) (mul_nonneg (by norm_num) c.beta_nonneg)
    _ = (4 * (c.beta * ‖c.response‖)) * ‖d‖ := by ring
    _ ≤ L * ‖d‖ := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)
    _ < 1 := by simpa [hL.ne'] using mul_lt_mul_of_pos_left hd hL
/-- It suffices to approximate the exact trajectory in graph norm by references
from the chosen atlas with a common local conditioning bound. -/
theorem mem_atlasTraces_of_reference_closure (heat : A → X)
    (charts : Set (GGHReferenceChart Q trace smoothData smoothRef)) (datum : S → A) (s : S)
    (x : X) (hit : criticalDuhamelGraph Q x = heat (datum s))
    {K : ℝ} (hK : 0 ≤ K) (hr : x ∈ closure {y | ∃ c ∈ charts,
      c.beta * ‖c.response‖ ≤ K ∧ c.reference = y}) :
    s ∈ atlasTraces Q heat trace smoothData smoothRef charts datum := by
  apply mem_atlasTraces_of_center_closure heat charts datum s hK
  rw [← hit]
  have cont : Continuous (criticalDuhamelGraph Q) := by unfold criticalDuhamelGraph; fun_prop
  apply Set.MapsTo.closure (f := criticalDuhamelGraph Q) _ cont hr
  rintro _ ⟨c, hc, hKc, rfl⟩
  exact ⟨c, hc, hKc, rfl⟩
end

namespace PhysicalSelection
open AttackOnStokes.Bridges SingularClosure MethbokeAddon.WeakFouriermanB

/-- Distinct supplied fronts with equal native half-order initial readout have
the same physical velocity and normalized pressure at every common time. -/
theorem agree_on_overlap {ν U V : ℝ} {a b : Field} {u v : Velocity} {p q : Pressure}
    (hν : 0 < ν) (hU : 0 < U) (hV : 0 < V)
    (F : InitialClassicalFront ν U a u p) (G : InitialClassicalFront ν V b v q)
    (hr : PhysicalData.initial a (PhysicalData.prefix_smooth_initial F hU) =
      PhysicalData.initial b (PhysicalData.prefix_smooth_initial G hV)) :
    ∀ t ∈ Ico 0 (min U V), u t = v t ∧ p t = q t := by
  have he := PhysicalData.eq_of_initial_eq _ _ hr
  subst b
  exact initial_classical_front_unique ν U V a u v p q hν hU hV F G

private theorem prefix_force_ae {ν T U : ℝ} {a : Field} {u : Velocity} {p : Pressure}
    (hν : 0 < ν) (F : InitialClassicalFront ν U a u p) (hT : 0 < T) (hTU : T < U) :
    (⇑(PhysicalData.prefixData hν F hT hTU).snd) =ᵐ[volume.restrict (Icc 0 T)]
      fun t => (Real.sqrt ν)⁻¹ • PhysicalForce.prefixForce F hT.le hTU t := by
  let f := PhysicalForce.prefixForce F hT.le hTU
  let hf := PhysicalForce.prefixForce_memLp F hT.le hTU
  filter_upwards [Lp.coeFn_smul (Real.sqrt ν)⁻¹ (hf.toLp f), hf.coeFn_toLp] with t hs ht
  exact hs.trans (congrArg (fun z : StokesSpectrum.H PhysicalChart.M => (Real.sqrt ν)⁻¹ • z) ht)

private theorem forceAt_congr {a b : Field} (h : a = b) (ha : SmoothSigmaZero a) (hb : SmoothSigmaZero b) :
    PhysicalForce.forceAt a ha = PhysicalForce.forceAt b hb := by subst b; rfl

/-- Independently supplied front witnesses with equal initial readouts have
the same normalized forcing and initial data on every common shorter window. -/
theorem prefixData_restrict {ν R T U V : ℝ} {a b : Field} {u v : Velocity} {p q : Pressure}
    (hν : 0 < ν) (hR : 0 < R) (hRT : R ≤ T) (hRU : R < U) (hTV : T < V)
    (F : InitialClassicalFront ν U a u p) (G : InitialClassicalFront ν V b v q)
    (hr : PhysicalData.initial a (PhysicalData.prefix_smooth_initial F (hR.trans hRU)) =
      PhysicalData.initial b (PhysicalData.prefix_smooth_initial G ((hR.trans_le hRT).trans hTV))) :
    let x := PhysicalData.prefixData hν F hR hRU
    let y := PhysicalData.prefixData hν G (hR.trans_le hRT) hTV
    x.fst = y.fst ∧ ⇑x.snd =ᵐ[volume.restrict (Icc 0 R)] ⇑y.snd := by
  refine ⟨hr, (prefix_force_ae hν F hR hRU).trans ?_⟩
  apply Filter.EventuallyEq.trans _ ((prefix_force_ae hν G (hR.trans_le hRT) hTV).symm.filter_mono
    (ae_mono (Measure.restrict_mono_set _ (Icc_subset_Icc_right hRT))))
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
  have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hRT⟩
  have vel := (agree_on_overlap hν (hR.trans hRU) ((hR.trans_le hRT).trans hTV) F G hr t
    ⟨ht.1, lt_min (ht.2.trans_lt hRU) (htT.2.trans_lt hTV)⟩).1
  exact congrArg (fun z : StokesSpectrum.H PhysicalChart.M => (Real.sqrt ν)⁻¹ • z)
    ((PhysicalForce.prefixForce_on F _ _ t ht).trans ((forceAt_congr vel _ _).trans
      (PhysicalForce.prefixForce_on G _ _ t htT).symm))

/-- A fixed sampling law misses at most a null set of ordinary regular data on
this window if their actual orbit graphs are almost surely approximable by
uniformly controlled references from the specified family. The bound can
depend on the draw and on this horizon. -/
theorem window_gap_of_reference_closure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) (a : Ω → Field) (ha : ∀ s, SmoothSigmaZero (a s))
    (sd : StokesSpectrum.H PhysicalChart.M → Prop) (sr : Periodic.Window T → Prop)
    (charts : Set (GGHReferenceChart (Periodic.product hT hν) Periodic.trace sd sr))
    (cover : ∀ᵐ s ∂μ, ∀ (u : Velocity) (p : Pressure) (H : GlobalSmoothNSE ν (a s) u p),
      ∃ K : ℝ, 0 ≤ K ∧ PhysicalData.orbitData hν H T ∈ closure {y | ∃ c ∈ charts,
        c.beta * ‖c.response‖ ≤ K ∧ c.reference = y}) :
    μ ({s | XRegular.Regular3 ν (a s)} \ atlasTraces (Periodic.product hT hν)
      (Periodic.heat hν) Periodic.trace sd sr charts (fun s => PhysicalData.initial (a s) (ha s))) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [cover] with s hs
  rintro ⟨⟨u, p, H⟩, miss⟩
  obtain ⟨K, hK, nearby⟩ := hs u p H
  exact miss (mem_atlasTraces_of_reference_closure _ charts _ s _ (PhysicalHit.orbit_hit hT hν H) hK nearby)

#print axioms window_gap_of_reference_closure
#print axioms prefixData_restrict
#print axioms agree_on_overlap
#print axioms StrongMeasureman.mem_atlasTraces_of_center_closure
end PhysicalSelection
end StrongMeasureman
