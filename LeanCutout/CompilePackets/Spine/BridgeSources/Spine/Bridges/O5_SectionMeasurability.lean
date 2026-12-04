import Spine.Bridges.DimensionalGGHMMSM
import Mathlib.MeasureTheory.Measure.OpenPos

/-! O5: native MMSM section measurability, candidate (not compiled).
The strict trace event is open without any existence, inverse-density,
regularity, or measure-one premise.  The finite-front adapter removes
measurability of arbitrary weak-path suprema: on a finite-action prefix,
ordinary local theory and weak-strong uniqueness identify every weak path
with the same classical solution. Those native analytical facts are exposed
as FiniteFrontInputs. The concrete Frechet spaces and fixed Gaussian laws
remain separate supplies. No universal admission or coverage is assumed.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

section StrictTrace

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω)
variable {S H X F Z : Type*}
    [TopologicalSpace S] [LieRing S] [Module ℝ S]
    [TopologicalSpace Z] [AddCommGroup Z] [Module ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (C : NativeModel M (S:=S) (H:=H) (X:=X) (F:=F) (Z:=Z))

/-- The actual strict-readout event is open. Keep the chart fixed and
vary only the critical correction. -/
theorem admitted_isOpen : IsOpen (admitted M C) := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro a ha
  obtain ⟨w, hw⟩ := ha
  let f : S → ℝ := fun b => criticalResponseGauge w.chart.beta
    ‖w.chart.response (C.stokes.heat (C.incl b) -
      criticalDuhamelGraph C.stokes.circle w.chart.reference)‖
  have hd : Continuous (fun b : S => C.stokes.heat (C.incl b) -
      criticalDuhamelGraph C.stokes.circle w.chart.reference) :=
    (C.stokes.heat.continuous.comp C.incl.continuous).sub continuous_const
  have hn : Continuous (fun b : S => ‖w.chart.response (C.stokes.heat (C.incl b) -
      criticalDuhamelGraph C.stokes.circle w.chart.reference)‖) :=
    (w.chart.response.continuous.comp hd).norm
  have hf : Continuous f := by
    change Continuous (fun b : S => (4 * w.chart.beta) *
      ‖w.chart.response (C.stokes.heat (C.incl b) -
        criticalDuhamelGraph C.stokes.circle w.chart.reference)‖)
    exact continuous_const.mul hn
  let V : Set S := {b | f b < 1}
  have ho : IsOpen V := isOpen_lt hf continuous_const
  have haV : a ∈ V := by
    change criticalResponseGauge w.chart.beta
      ‖w.chart.response (C.stokes.heat (C.incl a) -
        criticalDuhamelGraph C.stokes.circle w.chart.reference)‖ < 1
    rw [← hw]
    exact w.admitted.2.2
  apply Filter.mem_of_superset (ho.mem_nhds haV)
  intro b hb
  let ξ : H := C.incl b - C.stokes.trace w.chart.reference
  have he : C.stokes.trace w.chart.reference + ξ = C.incl b := by
    dsimp [ξ]
    abel
  refine ⟨⟨w.chart, ξ, ?_⟩, ?_⟩
  · refine ⟨w.chart.beta_nonneg, norm_nonneg _, ?_⟩
    rw [he]
    exact hb
  · exact he

theorem admitted_measurable [MeasurableSpace S] [OpensMeasurableSpace S] :
    MeasurableSet (admitted M C) := (admitted_isOpen M C).measurableSet

end StrictTrace

section Window

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω)
variable {S : Type*} [TopologicalSpace S]

/-- Ordinary finite-front interface. The open domain consists of data
whose smooth maximal solution exists strictly past horizon n. The native
finite-action equivalence requires the Serrin continuation estimate and
global weak existence, not almost-sure control or global regularity. -/
structure FiniteFrontInputs (datum : S → Field M)
    (charge mid : Field M → ℝ≥0∞) (ν : ℝ) (n : ℕ) where
  domain : Set S
  domainOpen : IsOpen domain
  velocity : S → ℝ → Field M
  finiteIff : ∀ a : S, a ∈ domain ↔ ∃ p : LHPath M ν (datum a),
    action M mid ν p.1 (Icc 0 (horizon n)) < ⊤
  agreement : ∀ a ∈ domain, ∀ (p : LHPath M ν (datum a))
    (t : ℝ), t ∈ Icc 0 (horizon n) → p.1 t = velocity a t
  timeContinuous : ∀ a ∈ domain,
    ContinuousOn (fun t => charge (velocity a t)) (Ioo 0 (horizon n))
  chargeContinuous : ∀ t ∈ Ioo 0 (horizon n),
    ContinuousOn (fun a => charge (velocity a t)) domain
  budgetContinuous : ContinuousOn
    (fun a => action M mid ν (velocity a) (Icc 0 (horizon n))) domain

/-- A strictly small continuous charge at one interior time gives
strictly small essential infimum. -/
theorem essInf_lt_at_continuous_time {f : ℝ → ℝ≥0∞} {T t : ℝ}
    {θ : ℝ≥0∞} (ht : t ∈ Ioo (0 : ℝ) T)
    (hc : ContinuousOn f (Ioo 0 T)) (hlt : f t < θ) :
    essInf f (volume.restrict (Ioo 0 T)) < θ := by
  classical
  by_contra hn
  let B : Set ℝ := Ioo 0 T ∩ f ⁻¹' Iio θ
  have hB : IsOpen B := hc.isOpen_inter_preimage isOpen_Ioo isOpen_Iio
  have hne : B.Nonempty := ⟨t, ht, hlt⟩
  have hge : ∀ᵐ r ∂volume.restrict (Ioo 0 T), θ ≤ f r :=
    (ae_essInf_le (f:=f) (μ:=volume.restrict (Ioo 0 T))).mono
      (fun _ hr => (le_of_not_gt hn).trans hr)
  have hnull : (volume.restrict (Ioo 0 T)) {r | ¬ θ ≤ f r} = 0 :=
    ae_iff.mp hge
  have hz : (volume.restrict (Ioo 0 T)) B = 0 :=
    measure_mono_null (fun _ hr => not_le_of_gt hr.2) hnull
  rw [Measure.restrict_apply hB.measurableSet, inter_eq_left.mpr
    (show B ⊆ Ioo 0 T from inter_subset_left)] at hz
  exact (hB.measure_ne_zero volume hne) hz

variable {datum : S → Field M} {charge mid : Field M → ℝ≥0∞}
    {ν : ℝ} {n : ℕ} (W : FiniteFrontInputs M datum charge mid ν n)

theorem prefix_action_eq {a : S} (ha : a ∈ W.domain)
    (p : LHPath M ν (datum a)) :
    action M mid ν p.1 (Icc 0 (horizon n)) =
      action M mid ν (W.velocity a) (Icc 0 (horizon n)) := by
  unfold action
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [W.agreement a ha p t ht]

/-- On the regular prefix, there is no measurable choice of weak paths
to make: all of them agree with the classical velocity. -/
theorem Q_eq_classical {a : S} (ha : a ∈ W.domain)
    (p0 : LHPath M ν (datum a)) {T : ℝ} (hT : T ≤ horizon n) :
    Q M charge ν T (datum a) =
      essInf (fun t => charge (W.velocity a t)) (volume.restrict (Ioo 0 T)) := by
  unfold Q
  have eq (p : LHPath M ν (datum a)) :
      essInf (fun t => charge (p.1 t)) (volume.restrict (Ioo 0 T)) =
        essInf (fun t => charge (W.velocity a t)) (volume.restrict (Ioo 0 T)) := by
    apply essInf_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [W.agreement a ha p t ⟨ht.1.le, ht.2.le.trans hT⟩]
  apply le_antisymm
  · exact iSup_le (fun p => (eq p).le)
  · rw [← eq p0]
    exact le_iSup (fun p : LHPath M ν (datum a) =>
      essInf (fun t => charge (p.1 t)) (volume.restrict (Ioo 0 T))) p0

/-- Arbitrary unions of the open time-slice tests are open. -/
def entrySet (D : ℝ) : Set S :=
  ⋃ r : {r : ℝ // r ∈ Ioo (0 : ℝ) (horizon n)},
    W.domain ∩ (fun a => charge (W.velocity a r.1)) ⁻¹' Iio (criticalThreshold D ν)

def budgetSet (k : ℕ) : Set S :=
  W.domain ∩ (fun a => action M mid ν (W.velocity a) (Icc 0 (horizon n))) ⁻¹'
    Iic (ENNReal.ofReal (k : ℝ))

theorem entrySet_isOpen (D : ℝ) : IsOpen (entrySet M W D) := by
  unfold entrySet
  exact isOpen_iUnion (fun r =>
    (W.chargeContinuous r.1 r.2).isOpen_inter_preimage W.domainOpen isOpen_Iio)

theorem budgetSet_measurable [MeasurableSpace S] [OpensMeasurableSpace S]
    (k : ℕ) : MeasurableSet (budgetSet M W k) := by
  unfold budgetSet
  obtain ⟨u, hu, he⟩ := continuousOn_iff_isClosed.mp W.budgetContinuous
    (Iic (ENNReal.ofReal (k : ℝ))) isClosed_Iic
  rw [inter_comm, he]
  exact hu.measurableSet.inter W.domainOpen.measurableSet

/-- Exact equality for the existing compiled MMSM section definition,
not a replacement by a different Galerkin budget event. -/
theorem sectionSet_eq_entry_inter_budget (D : ℝ) (k : ℕ) :
    sectionSet M datum charge mid D ν n k = entrySet M W D ∩ budgetSet M W k := by
  ext a
  constructor
  · intro h
    obtain ⟨T, _, hTN, hQ, p, hb⟩ := h
    have ha : a ∈ W.domain := (W.finiteIff a).2
      ⟨p, hb.trans_lt ENNReal.ofReal_lt_top⟩
    obtain ⟨r, hr, _, hsmall⟩ := exists_good_wiener_restart M charge hQ p
    have hrN : r ∈ Ioo (0 : ℝ) (horizon n) := ⟨hr.1, hr.2.trans hTN⟩
    have he : p.1 r = W.velocity a r := W.agreement a ha p r ⟨hrN.1.le, hrN.2.le⟩
    have hcharge : charge (W.velocity a r) < criticalThreshold D ν := by
      rw [← he]
      exact hsmall
    have hbudget : action M mid ν (W.velocity a) (Icc 0 (horizon n)) ≤
        ENNReal.ofReal (k : ℝ) := by
      rw [← prefix_action_eq M W ha p]
      exact hb
    exact ⟨mem_iUnion.mpr ⟨⟨r, hrN⟩, ha, hcharge⟩, ha, hbudget⟩
  · rintro ⟨he, hb⟩
    obtain ⟨r, ha, hr⟩ := mem_iUnion.mp he
    obtain ⟨p, _⟩ := (W.finiteIff a).1 ha
    let T : ℝ := (r.1 + horizon n) / 2
    have hr0 : 0 < r.1 := r.2.1
    have hrN : r.1 < horizon n := r.2.2
    have hrT : r.1 < T := by dsimp [T]; linarith
    have hTN : T < horizon n := by dsimp [T]; linarith
    have hT : 0 < T := hr0.trans hrT
    have hc : ContinuousOn (fun t => charge (W.velocity a t)) (Ioo 0 T) :=
      (W.timeContinuous a ha).mono (fun _ ht => ⟨ht.1, ht.2.trans hTN⟩)
    have hcharge : charge (W.velocity a r.1) < criticalThreshold D ν := hr
    refine ⟨T, hT, hTN, ?_, p, ?_⟩
    · rw [Q_eq_classical M W ha p hTN.le]
      exact essInf_lt_at_continuous_time ⟨hr0, hrT⟩ hc hcharge
    · rw [prefix_action_eq M W ha p]
      exact hb.2

theorem sectionSet_measurable [MeasurableSpace S] [OpensMeasurableSpace S]
    (D : ℝ) (k : ℕ) : MeasurableSet (sectionSet M datum charge mid D ν n k) := by
  rw [sectionSet_eq_entry_inter_budget M W D k]
  exact (entrySet_isOpen M W D).measurableSet.inter (budgetSet_measurable M W k)

/-- Stronger topological readout: the exact physical section is the
intersection of an open set and a closed set of the data space. -/
theorem sectionSet_locallyClosed (D : ℝ) (k : ℕ) :
    ∃ U V : Set S, IsOpen U ∧ IsClosed V ∧
      sectionSet M datum charge mid D ν n k = U ∩ V := by
  obtain ⟨V, hV, he⟩ := continuousOn_iff_isClosed.mp W.budgetContinuous
    (Iic (ENNReal.ofReal (k : ℝ))) isClosed_Iic
  have hb : budgetSet M W k = V ∩ W.domain := by
    unfold budgetSet
    rw [inter_comm, he]
  refine ⟨entrySet M W D ∩ W.domain, V,
    (entrySet_isOpen M W D).inter W.domainOpen, hV, ?_⟩
  rw [sectionSet_eq_entry_inter_budget M W D k, hb]
  ext a
  simp only [mem_inter_iff]
  tauto

end Window

section Handoff

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω)
variable {S H X F Z : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [LieRing S] [Module ℝ S]
    [TopologicalSpace Z] [AddCommGroup Z] [Module ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (C : NativeModel M (S:=S) (H:=H) (X:=X) (F:=F) (Z:=Z))

/-- The two exact measurability arguments of the compiled dimensional MMSM
assembly, at any fixed physical domain, dimension and viscosity.  This is
a conditional handoff; the finite-front inputs and concrete data/law
realizations are not proved by the statement itself. -/
theorem GGH_SECTION_MEASURABILITY_OF_FINITE_FRONTS
    (charge mid : Field M → ℝ≥0∞) (D ν : ℝ)
    (front : ∀ n : ℕ, FiniteFrontInputs M (datum M C) charge mid ν n) :
    MeasurableSet (admitted M C) ∧
      ∀ n k : ℕ, MeasurableSet (sectionSet M (datum M C) charge mid D ν n k) :=
  ⟨admitted_measurable M C, fun n k => sectionSet_measurable M (front n) D k⟩

end Handoff

#check @admitted_isOpen
#check @admitted_measurable
#check @sectionSet_measurable
#check @sectionSet_locallyClosed
#check @GGH_SECTION_MEASURABILITY_OF_FINITE_FRONTS

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
