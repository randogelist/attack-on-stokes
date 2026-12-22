import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHXi

/-! A positive lower bound at every odd anchor. Keep the two limits
in their original order. No sharp-cutoff reconstruction axiom is used. -/
set_option autoImplicit false
noncomputable section
namespace Secondgen.Admission.OddURH.AHVRPNTActivity
open Filter MeasureTheory LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic
open OverflowResidueRH
open scoped Topology

abbrev Occurrence := Fin entireXiPullbackOriginMultiplicity ⊕ EntireXiPullbackZeroOccurrence

theorem occurrence : Nonempty Occurrence := by
  rcases entireXiPullbackCanonicalHadamardLogDerivativeDataUnconditional.support_nonempty with
    hm | hi
  · exact ⟨Sum.inl ⟨0, Nat.pos_of_ne_zero hm⟩⟩
  · exact ⟨Sum.inr (Classical.choice hi)⟩

theorem lower (j : ℕ) (i : Occurrence) :
    0 < criticalResolventWeight (oddAnchor j) (AHVR.xiOrdinate i) ∧
      criticalResolventWeight (oddAnchor j) (AHVR.xiOrdinate i) ≤ principalReading j := by
  have ha : 0 < oddAnchor j := by unfold oddAnchor; positivity
  have hp (t : ℝ) : 0 < criticalResolventWeight (oddAnchor j) t := by
    unfold criticalResolventWeight
    positivity
  have hs : Summable (fun k => criticalResolventWeight (oddAnchor j) (AHVR.xiOrdinate k)) := by
    simpa only [criticalResolventWeight, zero_sub, neg_sq, add_comm (oddAnchor j ^ 2)]
      using (AHVR.xi_poisson_allOccurrences 0 (oddAnchor j) ha).summable
  refine ⟨hp _, ?_⟩
  rw [tendsto_nhds_unique (principal_response_limit j) (principal_window_limit j)]
  exact hs.le_tsum i (fun k _ => (hp _).le)

theorem reading_pos (j : ℕ) : 0 < principalReading j := by
  obtain ⟨i⟩ := occurrence
  exact lt_of_lt_of_le (lower j i).1 (lower j i).2

theorem prime_lower (j : ℕ) :
    ∀ᶠ N in atTop, ∀ᶠ X in atTop,
      principalReading j / 2 < principalMomentPNT.primeStatistic X (oddTest j N) := by
  have ht := (principal_response_limit j).eventually
    (Ioi_mem_nhds (half_lt_self (reading_pos j)))
  filter_upwards [ht] with N hN
  exact (principal_limit j N).eventually (Ioi_mem_nhds hN)

variable {G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero}
  {H : PrincipalAHVR}

theorem selected (E : AHVRPNTFamilyExtension G H principalMomentPNT)
    (ident : E.primeStatistic = selectedFamilies.grand.primeStatistic) (j : ℕ) :
    ∀ᶠ N in atTop, ∀ᶠ X in atTop,
      0 < selectedFamilies.grand.primeStatistic E.principalIndex X (oddTest j N) := by
  filter_upwards [prime_lower j] with N hN
  filter_upwards [hN] with X hX
  rw [← ident, E.principalPrime_eq]
  exact lt_trans (half_pos (reading_pos j)) hX

theorem trace_ne_zero (E : AHVRPNTFamilyExtension G H principalMomentPNT) :
    criticalTraceMeasure (G.data E.principalIndex) ≠ 0 := by
  intro hz
  have h := (principal_response_limit 0).eventually (Ioi_mem_nhds (reading_pos 0))
  obtain ⟨N,hN⟩ := h.exists
  change 0 < principalMomentPNT.zeroStatistic (oddTest 0 N) at hN
  rw [E.principalZeroStatistic_eq, E.principalMeasure_eq, hz] at hN
  simp at hN

#print axioms occurrence
#print axioms lower
#print axioms prime_lower
#print axioms selected
#print axioms trace_ne_zero
end Secondgen.Admission.OddURH.AHVRPNTActivity
