import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHPrincipal
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSpine

/-!
# Discharge the principal compact test and isolate the remaining estimates

For each odd argument and each tolerance, the principal prime-moment
statistic succeeds for a fixed radius at all sufficiently large prime
cutoffs. The only identification needed to reuse its value on another
datum is stated explicitly.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic
open scoped Topology

def principalReading (j : ℕ) : ℝ :=
  (AHVR.characterResponse (1 : DirichletCharacter ℂ 1)
    ((ahvrArgument (ahvrSampleShift 0) (j,0) : ℝ) : ℂ)).re

theorem principal_response_limit (j : ℕ) :
    Tendsto (fun N => principalMomentPNT.zeroStatistic (oddTest j N))
      atTop (𝓝 (principalReading j)) := by
  let x := ahvrArgument (ahvrSampleShift 0) (j,0)
  have hx : 3/2 < x := ahvrArgument_gt (ahvrSampleShift_nonneg 0) (j,0)
  have he : (∑' n, criticalResolventWeight (oddAnchor j) (AHVR.xiOrdinate n)) =
      principalReading j := by
    have hc := congrArg Complex.re
      (ahvrTrace_eq_response AHVR.principal_character_ahvr (show 1 < x by linarith))
    have hk (t : ℝ) : criticalResolventWeight (oddAnchor j) t = ahvrKernel 0 x t :=
      (ahvrKernel_eq_oddWeight j 0 t).symm
    simp_rw [hk, ahvrKernel_zero]
    exact hc
  rw [← he]
  exact principal_window_limit j

theorem principal_estimate (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ X in atTop,
      oddAnchor j * (principalReading j -
        principalMomentPNT.primeStatistic X (oddTest j N)) < ε := by
  have ht : Tendsto (fun N => oddAnchor j * (principalReading j -
      principalMomentPNT.zeroStatistic (oddTest j N))) atTop (𝓝 0) := by
    have h : Tendsto (fun N => oddAnchor j * (principalReading j -
        principalMomentPNT.zeroStatistic (oddTest j N))) atTop
        (𝓝 (oddAnchor j * (principalReading j - principalReading j))) :=
      (tendsto_const_nhds.sub (principal_response_limit j)).const_mul _
    rwa [sub_self,mul_zero] at h
  obtain ⟨N,hN⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  have hp : Tendsto (fun X => oddAnchor j * (principalReading j -
      principalMomentPNT.primeStatistic X (oddTest j N))) atTop
      (𝓝 (oddAnchor j * (principalReading j -
        principalMomentPNT.zeroStatistic (oddTest j N)))) :=
    (tendsto_const_nhds.sub (principalMomentPNT.reconstruction (oddTest j N))).const_mul _
  exact ⟨N,hp.eventually (Iio_mem_nhds hN)⟩

theorem principal_prime_bound (D : PoissonLelong.Datum)
    (read : ∀ j, fullResolvent D (oddAnchor j) = principalReading j) :
    PrimeBound D principalMomentPNT.primeStatistic := by
  refine (Eventually.of_forall ?_).frequently
  intro j
  obtain ⟨N,hN⟩ := principal_estimate j zero_lt_one
  rw [read j]
  exact ⟨N,(hN.mono fun _ hx => hx.le).frequently⟩

/-- Upon matching the principal datum, only the other indices need a
factor estimate. The family reconstruction and comparison of statistics
are explicit. No prime estimates are inferred for the other indices. -/
theorem selected_spine_iff_other_factors (C : DownwardProviders selectedFamilies)
    (cover : ZeroCover selectedFamilies.motivic.marked (grandMarked selectedFamilies.grand))
    (b : BrauerOrderSupply selectedFamilies.finiteHecke selectedFamilies.artin)
    {G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero}
    {H : PrincipalAHVR}
    (E : AHVRPNTFamilyExtension G H principalMomentPNT)
    (ident : E.primeStatistic = selectedFamilies.grand.primeStatistic)
    (read : ∀ j, fullResolvent (G.data E.principalIndex) (oddAnchor j) = principalReading j)
    (dec : ∀ i j, ResolventDecomposition (G.data i) (oddAnchor j))
    (A : ∀ i, i ≠ E.principalIndex → Factorization (G.data i)) :
    RHOnlyResults selectedUniversal selectedFamilies ↔
      AllDedekindContinuationsExist ∧
        ∀ i, ∀ h : i ≠ E.principalIndex,
          FactorBound (A i h).factor (selectedFamilies.grand.primeStatistic i) := by
  let W := fromAHVRPNT E dec
  refine (canonical_spine_iff selectedFamilies b).trans (and_congr Iff.rfl ?_)
  constructor
  · intro hu i hi
    have hg := ((selected_iff_grand_motivic C).mp hu).1
    rw [← ident]
    exact (W.iff_factor i (A i hi)).mp (hg i)
  · intro h
    have hg : GRAND_RH selectedFamilies.grand := by
      intro i
      by_cases hi : i = E.principalIndex
      · subst i
        apply (W.iff_prime E.principalIndex).mpr
        change PrimeBound (G.data E.principalIndex) (E.primeStatistic E.principalIndex)
        have eq : E.primeStatistic E.principalIndex = principalMomentPNT.primeStatistic :=
          funext fun X => funext (E.principalPrime_eq X)
        rw [eq]
        exact principal_prime_bound _ read
      · apply (W.iff_factor i (A i hi)).mpr
        change FactorBound (A i hi).factor (E.primeStatistic i)
        rw [ident]
        exact h i hi
    exact (selected_iff_grand_motivic C).mpr ⟨hg,restrictRH cover hg⟩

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
