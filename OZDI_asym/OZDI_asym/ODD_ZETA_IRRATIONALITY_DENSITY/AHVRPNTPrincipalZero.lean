import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AHVRPNTActivity

/-! A nonzero AHVRPNT critical trace forces an actual marked zero
at that index. This implication uses no universal line-law premise. -/
set_option autoImplicit false
noncomputable section
namespace Secondgen.Admission.OddURH.AHVRPNTPrincipalZero
open Filter MeasureTheory LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic
open scoped Topology

theorem trace_iff {ι : Type} {Z : ι → ℂ → Prop} (G : GlobalPLSIAdapter Z) (i : ι) :
    criticalTraceMeasure (G.data i) ≠ 0 ↔
      ∃ s : ℂ, Z i s ∧ s.re = (1:ℝ)/2 := by
  let V := {p : PoissonLelong.Plane | p.1 = 0}
  have total : criticalTraceMeasure (G.data i) Set.univ = (G.data i).divisor V := by
    rw [criticalTraceMeasure, Measure.map_apply measurable_snd MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ]
  constructor
  · intro hn
    by_contra he
    have sub : V ⊆ PoissonLelong.offZero (G.data i) := by
      intro p hp
      change p.1 = 0 at hp
      intro hz
      obtain ⟨s,hs,eq⟩ := G.no_extra_zeros i (Complex.mk p.1 p.2) hz
      have hr : p.1 = s.re - (1:ℝ)/2 := congrArg Complex.re eq
      exact he ⟨s,hs,sub_eq_zero.mp (hr.symm.trans hp)⟩
    apply hn
    apply Measure.measure_univ_eq_zero.mp
    exact total.trans (measure_mono_null sub (G.analytic i).offzero_null)
  · rintro ⟨s,hs,hr⟩ hz
    have hp := (G.analytic i).atom_positive _ (G.zero_readout i s hs)
    have sub : {((PoissonLelong.center s).re, (PoissonLelong.center s).im)} ⊆ V :=
      Set.singleton_subset_iff.mpr (show s.re - (1:ℝ)/2 = 0 from sub_eq_zero.mpr hr)
    have hn := lt_of_lt_of_le hp (measure_mono sub)
    rw [← total, hz] at hn
    exact (lt_irrefl (0 : ENNReal)) hn

variable {G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero}
  {H : PrincipalAHVR}

theorem selected (E : AHVRPNTFamilyExtension G H principalMomentPNT) :
    ∃ s : ℂ, selectedFamilies.grand.nontrivialZero E.principalIndex s ∧
      s.re = (1:ℝ)/2 :=
  (trace_iff G _).mp (AHVRPNTActivity.trace_ne_zero E)

/-- One matching family of compact tests suffices. No global
reconstruction hypothesis on the other indices is necessary. -/
theorem one_anchor (i : selectedFamilies.grand.Datum) (j : ℕ)
    (matchTests : ∀ N, Tendsto (fun X => principalMomentPNT.primeStatistic X (oddTest j N))
      atTop (𝓝 (∫ t : ℝ, oddTest j N t ∂(criticalTraceMeasure (G.data i))))) :
    ∃ s : ℂ, selectedFamilies.grand.nontrivialZero i s ∧ s.re = (1:ℝ)/2 := by
  apply (trace_iff G i).mp
  intro hz
  obtain ⟨N,hN⟩ := ((principal_response_limit j).eventually
    (Ioi_mem_nhds (AHVRPNTActivity.reading_pos j))).exists
  change 0 < principalMomentPNT.zeroStatistic (oddTest j N) at hN
  rw [tendsto_nhds_unique (principal_limit j N) (matchTests N), hz] at hN
  simp at hN

#print axioms trace_iff
#print axioms selected
#print axioms one_anchor
end Secondgen.Admission.OddURH.AHVRPNTPrincipalZero
