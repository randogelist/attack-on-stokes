import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHPrincipalSpine

/-!
# What the principal identification costs

The matched measure determines the critical resolvent. Equality of the
full resolvent with this value at even one anchor is equivalent to the
principal line law, given the decomposition there. We give a sufficient
condition in terms of the local completion itself, allowing any nonzero
constant normalization. The Universal root has no Brauer or continuation
existence hypothesis.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic
open scoped Topology

section Principal

variable {ι : Type} {Z : ι → ℂ → Prop} {G : GlobalPLSIAdapter Z} {H : PrincipalAHVR}

/-- Only the restricted trace is identified by the measure match. -/
theorem principal_critical_eq (E : AHVRPNTFamilyExtension G H principalMomentPNT)
    (j : ℕ) (d : ResolventDecomposition (G.data E.principalIndex) (oddAnchor j)) :
    criticalResolvent (G.data E.principalIndex) (oddAnchor j) = principalReading j := by
  refine tendsto_nhds_unique (testIntegral_tendsto d) ?_
  refine (principal_response_limit j).congr' (Eventually.of_forall ?_)
  intro N
  rw [E.principalZeroStatistic_eq, E.principalMeasure_eq]
  rfl

/-- A single exact value of the full trace is already a line criterion. -/
theorem principal_read_iff_line (E : AHVRPNTFamilyExtension G H principalMomentPNT)
    (j : ℕ) (d : ResolventDecomposition (G.data E.principalIndex) (oddAnchor j)) :
    fullResolvent (G.data E.principalIndex) (oddAnchor j) = principalReading j ↔
      ∀ s, Z E.principalIndex s → s.re = (1:ℝ)/2 := by
  rw [← principal_critical_eq E j d, ← sub_eq_zero]
  refine (AHVR_RESOLVENT_DEFECT_NULL_IFF_CRITICAL_LINE _
    (G.analytic E.principalIndex) _ d).trans ?_
  constructor
  · intro h s hs
    have hc := h (PoissonLelong.center s) (G.zero_readout E.principalIndex s hs)
    exact sub_eq_zero.mp (show s.re - (1:ℝ)/2 = 0 from hc)
  · intro h z hz
    obtain ⟨s,hs,rfl⟩ := G.no_extra_zeros E.principalIndex z hz
    exact show s.re - (1:ℝ)/2 = 0 from sub_eq_zero.mpr (h s hs)

/-- Agreement near one positive real point suffices. -/
def XiGerm (D : PoissonLelong.Datum) (j : ℕ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ D.F =ᶠ[𝓝 (oddAnchor j : ℂ)]
    fun z => c * OverflowResidueRH.entireRiemannXi (z + 1/2)

theorem XiGerm.read {D : PoissonLelong.Datum} {j : ℕ} (h : XiGerm D j) :
    fullResolvent D (oddAnchor j) = principalReading j := by
  obtain ⟨c,hc,he⟩ := h
  have eqXi : AHVR.Character.completion (1 : DirichletCharacter ℂ 1) =
      OverflowResidueRH.entireRiemannXi := by
    funext z
    simp [AHVR.Character.completion]
  have shift : (oddAnchor j : ℂ) + 1/2 =
      (ahvrArgument (ahvrSampleShift 0) (j,0) : ℝ) := by
    norm_num [oddAnchor, ahvrArgument, ahvrSampleShift] <;> ring
  change (logDeriv D.F (oddAnchor j : ℂ)).re = principalReading j
  rw [(logDeriv_congr_nhds he).self_of_nhds,
    logDeriv_const_mul (f := fun z : ℂ => OverflowResidueRH.entireRiemannXi (z + 1/2)) _ c hc,
    logDeriv_apply, deriv_comp_add_const, principalReading, AHVR.characterResponse, eqXi, shift]

end Principal

/-- The selected Universal root with the principal equality on the right. -/
theorem selected_urh_iff_anchor (C : DownwardProviders selectedFamilies)
    (cover : ZeroCover selectedFamilies.motivic.marked (grandMarked selectedFamilies.grand))
    {G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero}
    {H : PrincipalAHVR}
    (E : AHVRPNTFamilyExtension G H principalMomentPNT)
    (ident : E.primeStatistic = selectedFamilies.grand.primeStatistic)
    (dec : ∀ i j, ResolventDecomposition (G.data i) (oddAnchor j))
    (A : ∀ i, i ≠ E.principalIndex → Factorization (G.data i)) :
    UNIVERSAL_RH selectedUniversal ↔
      fullResolvent (G.data E.principalIndex) (oddAnchor 0) = principalReading 0 ∧
      ∀ i, ∀ h : i ≠ E.principalIndex,
        FactorBound (A i h).factor (selectedFamilies.grand.primeStatistic i) := by
  let W := fromAHVRPNT E dec
  have hp := principal_read_iff_line E 0 (dec E.principalIndex 0)
  constructor
  · intro hu
    have hg := ((selected_iff_grand_motivic C).mp hu).1
    refine ⟨hp.mpr (hg E.principalIndex), ?_⟩
    intro i hi
    rw [← ident]
    exact (W.iff_factor i (A i hi)).mp (hg i)
  · rintro ⟨h0,h⟩
    have hg : GRAND_RH selectedFamilies.grand := by
      intro i
      by_cases hi : i = E.principalIndex
      · subst i
        exact hp.mp h0
      · apply (W.iff_factor i (A i hi)).mpr
        change FactorBound (A i hi).factor (E.primeStatistic i)
        rw [ident]
        exact h i hi
    exact (selected_iff_grand_motivic C).mpr ⟨hg,restrictRH cover hg⟩

/-- Identify the principal completion at one specified germ. -/
theorem selected_urh_iff_xi (C : DownwardProviders selectedFamilies)
    (cover : ZeroCover selectedFamilies.motivic.marked (grandMarked selectedFamilies.grand))
    {G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero}
    {H : PrincipalAHVR}
    (E : AHVRPNTFamilyExtension G H principalMomentPNT)
    (ident : E.primeStatistic = selectedFamilies.grand.primeStatistic)
    (dec : ∀ i j, ResolventDecomposition (G.data i) (oddAnchor j))
    (A : ∀ i, i ≠ E.principalIndex → Factorization (G.data i))
    (xi : XiGerm (G.data E.principalIndex) 0) :
    UNIVERSAL_RH selectedUniversal ↔
      ∀ i, ∀ h : i ≠ E.principalIndex,
        FactorBound (A i h).factor (selectedFamilies.grand.primeStatistic i) := by
  rw [selected_urh_iff_anchor C cover E ident dec A]
  exact ⟨fun h => h.2, fun h => ⟨xi.read, h⟩⟩

theorem selected_spine_iff_xi (C : DownwardProviders selectedFamilies)
    (cover : ZeroCover selectedFamilies.motivic.marked (grandMarked selectedFamilies.grand))
    {G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero}
    {H : PrincipalAHVR}
    (E : AHVRPNTFamilyExtension G H principalMomentPNT)
    (ident : E.primeStatistic = selectedFamilies.grand.primeStatistic)
    (dec : ∀ i j, ResolventDecomposition (G.data i) (oddAnchor j))
    (A : ∀ i, i ≠ E.principalIndex → Factorization (G.data i))
    (xi : XiGerm (G.data E.principalIndex) 0)
    (b : BrauerOrderSupply selectedFamilies.finiteHecke selectedFamilies.artin) :
    RHOnlyResults selectedUniversal selectedFamilies ↔
      AllDedekindContinuationsExist ∧
      ∀ i, ∀ h : i ≠ E.principalIndex,
        FactorBound (A i h).factor (selectedFamilies.grand.primeStatistic i) :=
  (canonical_spine_iff selectedFamilies b).trans
    (and_congr Iff.rfl (selected_urh_iff_xi C cover E ident dec A xi))

#print axioms principal_critical_eq
#print axioms principal_read_iff_line
#print axioms XiGerm.read
#print axioms selected_urh_iff_anchor
#print axioms selected_urh_iff_xi
#print axioms selected_spine_iff_xi
#print axioms ahvrKernel_eq_oddWeight
#print axioms ahvrZeroTest_eq_oddTest
#print axioms principalMomentPNT
#print axioms principal_limit
#print axioms principal_ordinates
#print axioms principal_window_limit
#print axioms principal_response_limit
#print axioms principal_estimate
#print axioms principal_prime_bound
#print axioms literal_all_iff_exists
#print axioms canonical_spine
#print axioms canonical_spine_iff
#print axioms canonical_iff_gamma
#print axioms selected_urh_iff_gamma
#print axioms selected_spine_iff_primes
#print axioms selected_spine_of_factors
#print axioms selected_spine_iff_gamma
#print axioms selected_spine_iff_other_factors

end Secondgen.Admission.OddURH

end
