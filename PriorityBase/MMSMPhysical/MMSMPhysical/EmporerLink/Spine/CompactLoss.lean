import MMSMPhysical.EmporerLink.Spine.CompactScreen
import MMSMPhysical.main

/-! Exact defect from the best finite tests at each width. -/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace MMSMPhysical.EmporerLink
variable {i : MMSM.Case} {ν : MMSM.RealViscosity} {F : Flow i ν}

namespace Probes
variable (B : Probes i) (L : FixedLaw (Data i))

/-- The infimum ranges only over the fixed probe prefix and the prescribed
law's compact penalties. It does not range over arbitrary measurable tails. -/
def best (ν : MMSM.RealViscosity) (n N : ℕ) : ℝ≥0∞ :=
  ⨅ T : Test B L ν n N, T.screen.upper L

theorem loss_le_best (F : Flow i ν) (n N : ℕ) :
    L.μ (F.evolution.survives n)ᶜ ≤ B.best L ν n N :=
  le_iInf fun T => T.screen.loss_le L F

/-- One compact accuracy works at all sufficiently large widths. -/
theorem eventually_below (G : Graphs F) (n : ℕ) (δ : ℝ≥0∞)
    (hδ : L.μ (F.evolution.survives n)ᶜ < δ) :
    ∃ ε : Precision, ∀ᶠ N in atTop, ∃ T : Test B L ν n N,
      T.accuracy = ε ∧ T.screen.upper L < δ := by
  let D := F.evolution.survives n
  obtain ⟨b,hb,r,hr,hbr⟩ := ENNReal.exists_add_lt_of_add_lt
    (show L.μ Dᶜ + 0 < δ by simpa [D] using hδ)
  obtain ⟨c,hc,s,hs,hcs⟩ := ENNReal.exists_add_lt_of_add_lt
    (show L.μ Dᶜ + 0 < b by simpa using hb)
  obtain ⟨C,hsub,hC,hsmall⟩ := native_inner L (G.open_survival n) s hs
  have hC' : L.μ Cᶜ < b := by
    have hu : Cᶜ ⊆ Dᶜ ∪ (D \ C) := by
      intro a ha
      by_cases h : a ∈ D
      · exact Or.inr ⟨h,ha⟩
      · exact Or.inl h
    exact ((measure_mono hu).trans (measure_union_le _ _)).trans_lt
      ((ENNReal.add_lt_add hc hsmall).trans hcs)
  let ε : Precision := ⟨r / 2, ENNReal.half_pos hr.ne'⟩
  have htail : 2 * L.μ (core L ε)ᶜ ≤ r := by
    rw [two_mul]
    have h : L.μ (core L ε)ᶜ ≤ r / 2 := (core_spec L ε).2.2.le
    exact (add_le_add h h).trans_eq (ENNReal.add_halves r)
  refine ⟨ε, ?_⟩
  filter_upwards [B.detect L G n ε hC hsub] with N hN
  obtain ⟨T,he,hmiss⟩ := hN
  refine ⟨T,he,?_⟩
  rw [T.upper_eq, he]
  exact (add_le_add ((measure_mono hmiss).trans hC'.le) htail).trans_lt hbr

/-- The compact set is fixed by the law and one quarter of the target
tolerance, before selecting any time horizon or viscosity. -/
def quarter (δ : Precision) : Precision :=
  ⟨δ.val / 2 / 2, ENNReal.half_pos (ENNReal.half_pos δ.property.ne').ne'⟩

theorem fixed_accuracy (G : Graphs F) (n : ℕ) (δ : Precision)
    (hz : L.μ (F.evolution.survives n)ᶜ = 0) :
    ∀ᶠ N in atTop, ∃ T : Test B L ν n N,
      T.accuracy = quarter δ ∧
        L.μ.map T.screen.observe T.screen.missed < δ.val / 2 ∧
        T.screen.upper L < δ.val := by
  obtain ⟨C,hsub,hC,hsmall⟩ := native_inner L (G.open_survival n)
    (δ.val / 2) (ENNReal.half_pos δ.property.ne')
  have hC' : L.μ Cᶜ < δ.val / 2 := by
    have hu : Cᶜ ⊆ (F.evolution.survives n)ᶜ ∪ (F.evolution.survives n \ C) := by
      intro a ha
      by_cases h : a ∈ F.evolution.survives n
      · exact Or.inr ⟨h,ha⟩
      · exact Or.inl h
    have hu' := (measure_mono (μ := L.μ) hu).trans (measure_union_le _ _)
    rw [hz, zero_add] at hu'
    exact hu'.trans_lt hsmall
  have ht : 2 * L.μ (core L (quarter δ))ᶜ < δ.val / 2 := by
    have h : L.μ (core L (quarter δ))ᶜ < δ.val / 2 / 2 := (core_spec L (quarter δ)).2.2
    rw [two_mul]
    exact (ENNReal.add_lt_add h h).trans_eq (ENNReal.add_halves _)
  filter_upwards [B.detect L G n (quarter δ) hC hsub] with N hN
  obtain ⟨T,he,hmiss⟩ := hN
  refine ⟨T,he,?_,?_⟩
  · rw [Measure.map_apply T.screen.observe.continuous.measurable T.screen.measurable_missed]
    exact (measure_mono hmiss).trans_lt hC'
  rw [T.upper_eq, he]
  exact (ENNReal.add_lt_add ((measure_mono hmiss).trans_lt hC') ht).trans_eq
    (ENNReal.add_halves _)

theorem exact_loss (G : Graphs F) (n : ℕ) :
    Tendsto (B.best L ν n) atTop (𝓝 (L.μ (F.evolution.survives n)ᶜ)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    exact Eventually.of_forall fun N => hb.trans_le (B.loss_le_best L F n N)
  · intro b hb
    obtain ⟨_,h⟩ := B.eventually_below L G n b hb
    filter_upwards [h] with N hN
    obtain ⟨T,_,ht⟩ := hN
    exact (iInf_le (fun t : Test B L ν n N => t.screen.upper L) T).trans_lt ht

end Probes

abbrev ProbeFamily := ∀ i : MMSM.Case, Probes i

def CompactVanishes (B : ProbeFamily) (L : Laws) : Prop :=
  ∀ (i : MMSM.Case) (ν : MMSM.RealViscosity) (n : ℕ),
    Tendsto ((B i).best (L i) ν n) atTop (𝓝 0)

/-- This implication does not require the flow, graph or action. -/
theorem exhausts_of_compact (B : ProbeFamily) (L : Laws) (h : CompactVanishes B L) :
    Exhausts L := by
  intro i ν n δ hδ
  obtain ⟨N,hN⟩ := ((tendsto_order.1 (h i ν n)).2 δ hδ).exists
  unfold Probes.best at hN
  by_contra hn
  apply (not_le_of_gt hN)
  exact le_iInf fun T => le_of_not_gt fun hT => hn ⟨T.screen,hT⟩

theorem compact_iff_mmsm (B : ProbeFamily) (L : Laws) (U : Flows) (G : GraphFamily U) :
    CompactVanishes B L ↔ MMSM.MMSM Data (law L) (selection G) := by
  constructor
  · intro h
    exact MMSMPhysical.of_emporer L U G (exhausts_of_compact B L h)
  · intro h i ν n
    have hz : (L i).μ ((U i ν).evolution.survives n)ᶜ = 0 :=
      (MMSMPhysical.iff_window_null L U G).mp h i ν n
    have ht := (B i).exact_loss (L i) (G i ν) n
    rw [hz] at ht
    exact ht

theorem exhaustion_iff_mmsm (L : Laws) (U : Flows) (G : GraphFamily U) :
    Exhausts L ↔ MMSM.MMSM Data (law L) (selection G) :=
  ⟨MMSMPhysical.of_emporer L U G, fun h => exhausts_of_compact Probes.universal L
    ((compact_iff_mmsm Probes.universal L U G).mpr h)⟩

theorem compact_iff_cx (B : ProbeFamily) (A : CXCore.LocalAnalysis) (L : Laws) :
    CompactVanishes B L ↔ CX_quantum_exclusion Data (law L) (profile A.nativeFlows) :=
  (compact_iff_mmsm B L A.nativeFlows A.nativeGraphs).trans (A.equivalence L)

theorem exhaustion_iff_cx (A : CXCore.LocalAnalysis) (L : Laws) :
    Exhausts L ↔ CX_quantum_exclusion Data (law L) (profile A.nativeFlows) :=
  (exhaustion_iff_mmsm L A.nativeFlows A.nativeGraphs).trans (A.equivalence L)

/-- Transfer CX to the fixed list of tests by window calibration and exact
loss, then invoke the existing physical screen endpoint. -/
theorem compact_frontier (B : ProbeFamily) (A : CXCore.LocalAnalysis) (L : Laws)
    (cx : CX_quantum_exclusion Data (law L) (profile A.nativeFlows)) :
    MMSM.MMSM Data (law L) A.selected ∧ Exhausts L ∧ CompactVanishes B L := by
  have hw := (MMSMQuantumExclusion.cx_iff_windows Data (law L) (profile A.nativeFlows)
    (fun i ν => CXCore.restart_calibrated (A.nativeFlows i ν) (A.solvers i ν).restart)).mp cx
  have hv : CompactVanishes B L := by
    intro i ν n
    have hz : (L i).μ ((A.nativeFlows i ν).evolution.survives n)ᶜ = 0 := hw i ν n
    have ht := (B i).exact_loss (L i) (A.nativeGraphs i ν) n
    rw [hz] at ht
    exact ht
  have he := exhausts_of_compact B L hv
  exact ⟨MMSMPhysical.of_emporer L A.nativeFlows A.nativeGraphs he, he, hv⟩

end MMSMPhysical.EmporerLink
end
