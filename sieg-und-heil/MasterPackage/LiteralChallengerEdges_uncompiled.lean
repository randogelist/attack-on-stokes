import MasterPackage.AffineSingularSeriesPositivityV33
import MasterPackage.NativeCayleyMinimalAX
import MasterPackage.UniformApproximationEdges_uncompiled
import LanglandsAssembly.AHVRPNTSharpCutoffMaster

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.LiteralChallengerEdges

open LanglandsAssembly SectorIdentity SectorIdentityMinimal
open GPTraceMomentRib ZeroLineSectorGPRib AffineCorrelationSectorGPRib
open GoldbachSectorGPRib ArithmeticSpecialisations
open AffineTailTwinReductionV30 AffinePrimePowerStrippingV31
open AffineSingularSeriesPositivityV33 NativeCayleyMinimalAX

/-!
SOURCE ONLY — UNCOMPILED.
Direct literal GP paths to the six challengers avoid both the old exact
one-point task presentation and the old globally uniform Herglotz series.
V32/V33 are prepared upstream dependencies, not certified inputs.
-/

/-- Independent direct traces; no one-point or Herglotz provider is needed
to define the remaining three coordinates. -/
def THREE_LITERAL_TRACE_ROOT (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs) (P : ZeroLineTaskPresentation U) : Prop :=
  GPTraceMomentAt (zeroLineTraceData AX.AX_CAYLEY_STRUCTURAL U P) .zeroLine ∧
  GPTraceMomentAt affineCorrelationTraceData .affineCorrelation ∧
  GPTraceMomentAt goldbachPrefixTraceData .goldbachReflection

/-- The arithmetic branch alone provides all three prime-pattern challengers
once literal singular products converge. -/
theorem AFFINE_TRACE_TO_DICKSON_HARDY_LITTLEWOOD_TPC
    (hSing : AffineSingularSeriesSector)
    (h : GPTraceMomentAt affineCorrelationTraceData .affineCorrelation) :
    CHALLENGER_DICKSON ∧ CHALLENGER_HARDY_LITTLEWOOD ∧ CHALLENGER_TWIN_PRIME := by
  have hCorr := AFFINE_CORRELATION_TRACE_TO_SECTOR h
  have hAffine : AffineSector :=
    AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mpr ⟨hSing, hCorr⟩
  have hTail : AffineTailPrimeCountPositiveSector :=
    AFFINE_CORRELATION_AND_STRIPPING_TO_AFFINE_TAIL
      hCorr NATIVE_AFFINE_PRIME_POWER_STRIPPING
  exact ⟨AFFINE_TAIL_PRIME_COUNT_POSITIVE_TO_DICKSON hTail,
    AFFINE_HARDY_LITTLEWOOD_TO_FIXED_SHIFT hAffine,
    AFFINE_TAIL_TO_TWIN_PRIME hTail⟩

/-- The literal three-trace route plus actual sharp reconstruction supplies
all six challengers. No interpolation or exact countable one-point provider
appears in this theorem type. -/
theorem THREE_LITERAL_TRACES_AND_SHARP_TO_CHALLENGERS
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ZeroLineTaskPresentation U) (hSing : AffineSingularSeriesSector)
    (hSharp : CHALLENGER_AHVRPNT)
    (h : THREE_LITERAL_TRACE_ROOT U AX P) :
    CHALLENGERS U := by
  obtain ⟨hZero, hAffine, hGold⟩ := h
  obtain ⟨hDickson, hHL, hTPC⟩ :=
    AFFINE_TRACE_TO_DICKSON_HARDY_LITTLEWOOD_TPC hSing hAffine
  have hRH : CHALLENGER_UNIVERSAL_RH U :=
    SpectralSpecialisations.ZERO_LINE_TO_UNIVERSAL_RH
      AX.AX_CAYLEY_STRUCTURAL U
      (ZERO_LINE_TRACE_TO_SECTOR AX.AX_CAYLEY_STRUCTURAL U P hZero)
  have hGB : CHALLENGER_STRONG_GOLDBACH :=
    GOLDBACH_ALL_RANGE_WEIGHTED_POSITIVE_TO_STRONG_GOLDBACH
      (PREFIX_TRACE_TO_GOLDBACH_SECTOR hGold)
  exact ⟨hRH, hSharp, hDickson, hHL, hTPC, hGB⟩

/-- Native Cayley specialization removes the historical structural AX input. -/
theorem NATIVE_CAYLEY_THREE_LITERAL_TRACES_AND_SHARP_TO_CHALLENGERS
    (U : UniversalCompletedLFamily) (P : ZeroLineTaskPresentation U)
    (hSing : AffineSingularSeriesSector) (hSharp : CHALLENGER_AHVRPNT)
    (h : THREE_LITERAL_TRACE_ROOT U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) :
    CHALLENGERS U :=
  THREE_LITERAL_TRACES_AND_SHARP_TO_CHALLENGERS
    U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P hSing hSharp h

/-- One point -> separate Langlands selected-family conclusions, including
Ramanujan, under the EXISTING explicit analytic and cross-family conditions.
No identification of that selected family with arbitrary U is asserted. -/
theorem MASTER_ONE_POINT_TO_SELECTED_LANGLANDS_AND_RAMANUJAN
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (h : MASTER_FORMULATION_AHVR_MINIMAL U AX)
    (C : AHVRPNTSharpCutoff.SharpCutoffMasterConditionsWithoutDuality) :
    AHVRPNTSharpCutoff.MasterConclusions C.expand :=
  AHVRPNTSharpCutoff.AHVRPNT_NATIVE_DUALITY_MASTER_CLOSURE C
    (SpectralSpecialisations.ONE_POINT_TO_SHARP_AHVRPNT (h .onePoint))

/-- The literal challenger bundle already contains the required sharp
reconstruction; the same conditional cross-package link needs no GP atlas. -/
theorem CHALLENGERS_TO_SELECTED_LANGLANDS_AND_RAMANUJAN
    (U : UniversalCompletedLFamily) (h : CHALLENGERS U)
    (C : AHVRPNTSharpCutoff.SharpCutoffMasterConditionsWithoutDuality) :
    AHVRPNTSharpCutoff.MasterConclusions C.expand :=
  AHVRPNTSharpCutoff.AHVRPNT_NATIVE_DUALITY_MASTER_CLOSURE C h.2.1

#print axioms AFFINE_TRACE_TO_DICKSON_HARDY_LITTLEWOOD_TPC
#print axioms THREE_LITERAL_TRACES_AND_SHARP_TO_CHALLENGERS
#print axioms NATIVE_CAYLEY_THREE_LITERAL_TRACES_AND_SHARP_TO_CHALLENGERS
#print axioms MASTER_ONE_POINT_TO_SELECTED_LANGLANDS_AND_RAMANUJAN
#print axioms CHALLENGERS_TO_SELECTED_LANGLANDS_AND_RAMANUJAN

end MasterPackage.LiteralChallengerEdges
