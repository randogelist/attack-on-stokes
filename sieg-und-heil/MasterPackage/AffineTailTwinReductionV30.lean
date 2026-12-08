import MasterPackage.ReducedCanonicalGPMasterV29

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineTailTwinReductionV30

open LanglandsAssembly
open ChallengerDefinitions
open ArithmeticSpecialisations
open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open CanonicalGPHVRRib
open MomentBKQRRib
open TwinSectorGPRib
open AHVRCanonicalGPBridgeV26
open GPMasterInputV27
open CanonicalAllSectorGPMasterV28
open ReducedCanonicalGPMasterV29

/-!
# Affine-tail absorption of the twin coordinate

The affine-tail sector quantifies over every eligible finite positive-slope
affine system.  In particular it contains the system `n, n + 2`.  Therefore
the separate twin GP coordinate is not an independent root obligation once the
affine-tail coordinate is available.
-/

/-- The distinguished two-shift pattern is nonempty. -/
theorem twinPair_nonempty :
    (pairPattern 2).Nonempty := by
  simp [ShiftPattern.Nonempty, pairPattern]

/-- The distinguished twin pattern has no local prime obstruction. -/
theorem twinPair_admissible :
    (pairPattern 2).Admissible := by
  intro p hp
  refine ⟨p - 1, Nat.sub_lt hp.pos (by norm_num), ?_⟩
  intro L hL
  change L ∈
    ((pairPattern 2).shifts.image
      (fun h => (⟨1, h⟩ : AffineForm))) at hL
  rcases Finset.mem_image.mp hL with ⟨h, hh, rfl⟩
  have hh' : h = 0 ∨ h = 2 := by
    simpa [pairPattern] using hh
  rcases hh' with rfl | rfl
  · change (p - 1) % p ≠ 0
    rw [Nat.mod_eq_of_lt (Nat.sub_lt hp.pos (by norm_num))]
    omega
  · change (p - 1 + 2) % p ≠ 0
    have heq : p - 1 + 2 = p + 1 := by
      omega
    rw [heq]
    have hmod : (p + 1) % p = 1 := by
      calc
        (p + 1) % p = (0 + 1) % p := by
          rw [Nat.add_mod, Nat.mod_self,
            Nat.mod_eq_of_lt hp.one_lt]
        _ = 1 := Nat.mod_eq_of_lt hp.one_lt
    rw [hmod]
    norm_num

/-- The affine realization of `n, n + 2` is eligible. -/
theorem twinPair_eligible :
    (pairPattern 2).toAffineSystem.Eligible :=
  shiftPattern_eligible
    (pairPattern 2) twinPair_nonempty twinPair_admissible

/-- Simultaneous primality of the twin affine system is literal `TwinAt`. -/
theorem twinAt_of_pairPattern_primePattern
    {n : ℕ}
    (h : (pairPattern 2).toAffineSystem.PrimePatternAt n) :
    AttackOnTPC.TwinAt n := by
  unfold FiniteAffineSystem.PrimePatternAt at h
  constructor
  · have h0 := h (⟨1, 0⟩ : AffineForm) (by
      change (⟨1, 0⟩ : AffineForm) ∈
        ((pairPattern 2).shifts.image
          (fun a => (⟨1, a⟩ : AffineForm)))
      exact Finset.mem_image.mpr
        ⟨0, by simp [pairPattern], rfl⟩)
    simpa [AffineForm.eval] using h0
  · have h2 := h (⟨1, 2⟩ : AffineForm) (by
      change (⟨1, 2⟩ : AffineForm) ∈
        ((pairPattern 2).shifts.image
          (fun a => (⟨1, a⟩ : AffineForm)))
      exact Finset.mem_image.mpr
        ⟨2, by simp [pairPattern], rfl⟩)
    simpa [AffineForm.eval] using h2

/-- The all-affine finite-tail law already implies cofinal twin primes. -/
theorem AFFINE_TAIL_TO_TWIN_PRIME
    (h : AffineTailPrimeCountPositiveSector) :
    AttackOnTPC.TwinPrimeConjecture := by
  have hDickson : FiniteAffineSystem.DicksonConjecture :=
    AFFINE_TAIL_PRIME_COUNT_POSITIVE_TO_DICKSON h
  intro R
  obtain ⟨n, hRn, hpattern⟩ :=
    hDickson (pairPattern 2).toAffineSystem twinPair_eligible R
  exact ⟨n, hRn, twinAt_of_pairPattern_primePattern hpattern⟩

/--
In the canonical provider-defined moment tower, the affine-tail GP coordinate
reconstructs the twin GP coordinate theoremically.
-/
theorem CANONICAL_AFFINE_TAIL_GP_TO_TWIN_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (hTail :
      GPTraceMomentAt
        (gpTraceDataOfHausdorff
          (canonicalAllSectorHausdorffData U AX P))
        .affineTail) :
    GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (canonicalAllSectorHausdorffData U AX P))
      .twinPair := by
  have hTailSector :
      AHVRSectorStatementMinimal U AX .affineTail := by
    apply
      (P.toPointwise AX zeroBackgroundHausdorffData
        .affineTail).mpr
    simpa [
      canonicalAllSectorHausdorffData,
      allSectorHausdorffData
    ] using hTail
  change AffineTailPrimeCountPositiveSector at hTailSector
  have hTwinSector :
      AHVRSectorStatementMinimal U AX .twinPair := by
    change TwinGPTailSector
    exact AttackOnTPC.TPC_IFF_GP_TAIL_FLOOR.mp
      (AFFINE_TAIL_TO_TWIN_PRIME hTailSector)
  have hTwinGP :=
    (P.toPointwise AX zeroBackgroundHausdorffData
      .twinPair).mp hTwinSector
  simpa [
    canonicalAllSectorHausdorffData,
    allSectorHausdorffData
  ] using hTwinGP

#print axioms MasterPackage.AffineTailTwinReductionV30.twinPair_admissible
#print axioms MasterPackage.AffineTailTwinReductionV30.AFFINE_TAIL_TO_TWIN_PRIME
#print axioms MasterPackage.AffineTailTwinReductionV30.CANONICAL_AFFINE_TAIL_GP_TO_TWIN_GP

end MasterPackage.AffineTailTwinReductionV30
