import MasterPackage.IndependentDenseOnePointEdges_uncompiled
import MasterPackage.IndependentInterpolationEdges_uncompiled
import MasterPackage.AffinePrimePowerStrippingV31
import MasterPackage.AffineTailTwinReductionV30
import GoldbachConjecture.AHVRSpectralReadout
import LanglandsAssembly.AHVRPNTSharpCutoffMaster
import MasterPackage.GenuineHerglotzData

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.IndependentSpectralArithmeticEdges

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open ArithmeticSpecialisations
open ChallengerDefinitions
open GPTraceMomentRib
open CanonicalGPHVRRib
open MomentBKQRRib
open FiveFormulations
open FiveFormulationsV2
open BKQRHerglotzSamplingRib
open GenuineHerglotz
open ZeroLineSectorGPRib
open AffineCorrelationSectorGPRib
open AffinePrimePowerStrippingV31
open AffineTailTwinReductionV30
open IndependentDenseOnePointEdges
open IndependentInterpolationEdges
open GoldbachSectorGPRib
open GoldbachConjecture.FiniteCore
open GoldbachConjecture.QuarterScaleArithmetic
open GoldbachConjecture.UnifiedSpectralCertificate
open GoldbachConjecture.AHVRSpectralReadout

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
Cross-connect the repaired one-point GP root, the spectral transport chain,
and the actual Goldbach reflection sector. A unified spectral certificate
supplies both the zero-line sector and an eventual Goldbach route; it is
NOT derived from ordinary RH or affine Hardy--Littlewood alone.
-/

/-- The reverse finite-window reduction needs only X = n. -/
theorem DICKSON_IFF_AFFINE_TAIL :
    FiniteAffineSystem.DicksonConjecture ↔ AffineTailPrimeCountPositiveSector := by
  constructor
  · intro h S he R
    obtain ⟨n, hn, hp⟩ := h S he R
    refine ⟨n, hn, ?_⟩
    classical
    unfold affineTailPrimePatternCount
    exact Finset.card_pos.mpr
      ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, hp⟩⟩
  · exact AFFINE_TAIL_PRIME_COUNT_POSITIVE_TO_DICKSON

/-- Literal prime-pair existence implies positive prime-only log mass. -/
theorem weightedCount_pos_of_pair {N : ℕ}
    (h : HasPrimePair N) : 0 < weightedCount N := by
  classical
  obtain ⟨p, q, hp, hq, hpq⟩ := h
  have hpN : p < N := by have := hq.pos; omega
  have hsub : N - p = q := by omega
  unfold weightedCount
  have hmem : p ∈ (Finset.range N).filter
      (fun a => a.Prime ∧ (N - a).Prime) :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hpN, hp, by rw [hsub]; exact hq⟩
  have hle : Real.log (p : ℝ) * Real.log ((N - p : ℕ) : ℝ) ≤
      ∑ a ∈ (Finset.range N).filter
        (fun a => a.Prime ∧ (N - a).Prime),
          Real.log (a : ℝ) * Real.log ((N - a : ℕ) : ℝ) :=
    Finset.single_le_sum (fun a ha => by
      have hh := (Finset.mem_filter.mp ha).2
      exact mul_nonneg hh.1.log_pos.le hh.2.log_pos.le) hmem
  rw [hsub] at hle
  exact (mul_pos hp.log_pos hq.log_pos).trans_le hle

theorem STRONG_GOLDBACH_IFF_WEIGHTED_SECTOR :
    StrongGoldbach ↔ GoldbachAllRangeWeightedPositiveSector :=
  ⟨fun h N h4 he => weightedCount_pos_of_pair (h N h4 he),
    GOLDBACH_ALL_RANGE_WEIGHTED_POSITIVE_TO_STRONG_GOLDBACH⟩

/-- The actual finite exceptional prefix is explicit, rather than silently
promoting an eventual result to all-range Goldbach. -/
theorem GOLDBACH_FINITE_PREFIX_CLOSURE
    (h : EventualStrongGoldbach) :
    ∃ K : ℕ, GoldbachValidUpTo K → GoldbachAllRangeWeightedPositiveSector := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, ?_⟩
  intro hPrefix N h4 he
  by_cases hn : N ≤ K
  · exact hPrefix N hn h4 he
  · exact weightedCount_pos_of_pair (hK N h4 he (by omega))

/-- The parity-energy identity converts the arithmetic Goldbach sector to
strict positivity of the actual finite character-energy gap. -/
theorem parityGap_eq_totient_mul_weightedCount
    (I : ParityEnergyIdentity) (N : ℕ) [NeZero N]
    (h4 : 4 ≤ N) (he : 2 ∣ N) :
    parityGap N = (N.totient : ℝ) * weightedCount N := by
  have hi := I N h4 he
  unfold parityGap
  linarith

theorem GOLDBACH_IFF_CHARACTER_PARITY_GAP
    (I : ParityEnergyIdentity) :
    StrongGoldbach ↔
      ∀ (N : ℕ) [NeZero N], 4 ≤ N → 2 ∣ N → 0 < parityGap N := by
  constructor
  · intro h N _ h4 he
    rw [parityGap_eq_totient_mul_weightedCount I N h4 he]
    have htot : 0 < (N.totient : ℝ) := by
      exact_mod_cast (Nat.totient_pos.mpr (show 0 < N by omega))
    exact mul_pos htot (weightedCount_pos_of_pair (h N h4 he))
  · intro h N h4 he
    letI : NeZero N := ⟨by omega⟩
    have hg := h N h4 he
    rw [parityGap_eq_totient_mul_weightedCount I N h4 he] at hg
    have htot : 0 < (N.totient : ℝ) := by
      exact_mod_cast (Nat.totient_pos.mpr (show 0 < N by omega))
    exact pair_of_weightedCount_pos ((mul_pos_iff_of_pos_left htot).mp hg)

/-- Countable one-point convergence enters literal Dirichlet GRH through
the project's exact remaining character-level analytic providers. -/
theorem COUNTABLE_ONE_POINT_TO_DIRICHLET_GRH
    (P : ApproximateSharpPresentation) (h : CountableSharpConvergence P)
    (C : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive →
        AHVRPNTSharpCutoff.CharacterSharpCutoffProvidersWithoutDuality χ) :
    PoissonLelong.PrimitiveDirichletGRH :=
  AHVRPNTSharpCutoff.AHVRPNT_SHARP_CUTOFF_TO_GRH_NATIVE_DUALITY C
    ((SHARP_AHVRPNT_IFF_COUNTABLE_CONVERGENCE P).mpr h)

/-- Cross-family spectral transport remains explicit in C; this uses the
existing registered chain, not an unconditional Dirichlet-to-Universal claim. -/
theorem COUNTABLE_ONE_POINT_TO_SPECTRAL_ATLAS
    (P : ApproximateSharpPresentation) (h : CountableSharpConvergence P)
    (C : AHVRPNTSharpCutoff.SharpCutoffMasterConditionsWithoutDuality) :
    AHVRPNTSharpCutoff.MasterConclusions C.expand :=
  AHVRPNTSharpCutoff.AHVRPNT_NATIVE_DUALITY_MASTER_CLOSURE C
    ((SHARP_AHVRPNT_IFF_COUNTABLE_CONVERGENCE P).mpr h)

/-- One actual spectral Goldbach certificate closes two different master
coordinates after the explicitly supplied readout, arc and finite-prefix
conditions. No claim that these conditions follow from RH alone. -/
theorem SPECTRAL_GOLDBACH_TO_ZERO_AND_REFLECTION
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs) {κ : ℝ}
    (hκ : 0 < κ)
    (hCert : GOLDBACH_AHVR_SPECTRAL_CERTIFICATE U κ)
    (hReadout : AHVRReadoutTransfer κ)
    (hSplit : BinaryFourierSplit)
    (hMajor : PoissonLelong.PrimitiveDirichletGRH → QuarterScaleMajorArcEstimate) :
    AHVRSectorStatementMinimal U AX .zeroLine ∧
      ∃ K : ℕ, GoldbachValidUpTo K →
        AHVRSectorStatementMinimal U AX .goldbachReflection := by
  have hCover : UNIVERSAL_RH_PLUS (coveredFamily U) :=
    ((proxy_iff_coveredRH_and_margin U (spectralPredictedTotal κ)).mp hCert).1
  have hU : UNIVERSAL_RH_PLUS U := ((coveredRH_iff U).mp hCover).1
  refine ⟨?_, ?_⟩
  · exact (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss
      AX.AX_CAYLEY_STRUCTURAL U).mp hU
  · exact GOLDBACH_FINITE_PREFIX_CLOSURE
      (EVENTUAL_STRONG_GOLDBACH_OF_AHVR_CERTIFICATE_AND_ADAPTERS
        hκ hCert hReadout hSplit hMajor)

/-- Three substantive inputs: one-point GP, affine GP, joint spectral Goldbach.
The joint certificate is not an independent proof of its component conjectures.
Stripping remains explicit until a matching native V33 check is available. -/
theorem REPAIRED_MASTER_OF_TWO_GP_AND_JOINT_SPECTRAL
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P0 : ZeroLineTaskPresentation U) (P : ApproximateSharpPresentation)
    (hs : AffineSingularSeriesSector)
    (stripping : AffinePrimePowerStrippingProvider)
    (hOne : GPTraceMomentAt (gpTraceDataOfHausdorff (repairedTower U AX P0 P)) .onePoint)
    (hAffine : GPTraceMomentAt (gpTraceDataOfHausdorff (repairedTower U AX P0 P)) .affineCorrelation)
    {κ : ℝ} (hκ : 0 < κ)
    (hCert : GOLDBACH_AHVR_SPECTRAL_CERTIFICATE U κ)
    (hReadout : AHVRReadoutTransfer κ)
    (hSplit : BinaryFourierSplit)
    (hMajor : PoissonLelong.PrimitiveDirichletGRH → QuarterScaleMajorArcEstimate) :
    ∃ K : ℕ, GoldbachValidUpTo K → MASTER_FORMULATION_AHVR_MINIMAL U AX := by
  have h1 := (REPAIRED_ALL_SECTOR_AHVR_IFF_GP U AX P0 P hs .onePoint).mpr hOne
  have ha := (REPAIRED_ALL_SECTOR_AHVR_IFF_GP U AX P0 P hs .affineCorrelation).mpr hAffine
  have ha' : AffineSector := ha
  have ht := AFFINE_CORRELATION_AND_STRIPPING_TO_AFFINE_TAIL
    (AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mp ha').2 stripping
  have hTwin : TwinGPTailSector := AttackOnTPC.TPC_IFF_GP_TAIL_FLOOR.mp
    (AFFINE_TAIL_TO_TWIN_PRIME ht)
  obtain ⟨hz, K, hK⟩ :=
    SPECTRAL_GOLDBACH_TO_ZERO_AND_REFLECTION U AX hκ hCert hReadout hSplit hMajor
  refine ⟨K, ?_⟩
  intro hPrefix sector
  cases sector with
  | zeroLine => exact hz
  | onePoint => exact h1
  | affineCorrelation => exact ha
  | affineTail => exact ht
  | twinPair => exact hTwin
  | goldbachReflection => exact hK hPrefix

/-- Exact five-formulation path after the two structural repairs.
The local-tail, genuine-analytic and sampling providers must still be built. -/
theorem REPAIRED_MASTER_IFF_GENUINE_HERGLOTZ
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P0 : ZeroLineTaskPresentation U) (P : ApproximateSharpPresentation)
    (hs : AffineSingularSeriesSector) (D : GenuineHerglotzData)
    (I : BKQRHerglotzSamplingIdentification
      (derivedBKQRData (repairedTower U AX P0 P)) D.toHerglotzData)
    (L : LocalTailExpansion
      (derivedBKQRData (repairedTower U AX P0 P)) D.toHerglotzData) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ↔ GenuineHerglotzFormulation D := by
  have hEdge (sector : MasterSector) :
      AHVRSectorStatementMinimal U AX sector ↔ HerglotzAt D.toHerglotzData sector :=
    (REPAIRED_ALL_SECTOR_AHVR_IFF_GP U AX P0 P hs sector).trans
      ((CANONICAL_GP_TRACE_MOMENT_AT_IFF_HVR_MOMENT_AT
        (repairedTower U AX P0 P) sector).trans
        ((HVR_MOMENT_AT_IFF_DERIVED_BKQR_AT
          (repairedTower U AX P0 P) sector).trans
          (BKQR_IFF_HERGLOTZ_OF_LOCAL_TAILS _ _ I L sector)))
  exact ⟨fun h s => (hEdge s).mp (h s), fun h s => (hEdge s).mpr (h s)⟩

#print axioms DICKSON_IFF_AFFINE_TAIL
#print axioms STRONG_GOLDBACH_IFF_WEIGHTED_SECTOR
#print axioms GOLDBACH_IFF_CHARACTER_PARITY_GAP
#print axioms COUNTABLE_ONE_POINT_TO_DIRICHLET_GRH
#print axioms COUNTABLE_ONE_POINT_TO_SPECTRAL_ATLAS
#print axioms SPECTRAL_GOLDBACH_TO_ZERO_AND_REFLECTION
#print axioms REPAIRED_MASTER_OF_TWO_GP_AND_JOINT_SPECTRAL
#print axioms REPAIRED_MASTER_IFF_GENUINE_HERGLOTZ

end MasterPackage.IndependentSpectralArithmeticEdges
