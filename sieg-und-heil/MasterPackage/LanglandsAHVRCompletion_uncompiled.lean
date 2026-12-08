import MasterPackage.LanglandsCompletionResidual_uncompiled
import LanglandsAssembly.PLSIAHVRPNTExhaustion

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace MasterPackage.LanglandsAHVRCompletion

open LanglandsAssembly
open LanglandsAssembly.NativeImports
open PoissonLelongTopLevel
open PLSIAxiomatic
open LanglandsUnified
open LanglandsCompletionResidual

/-!
The exact master already supplies family-wide AHVRPNT reconstruction
against the critical trace. Do not assume that same convergence again.

Only the nonprincipal AHVR operator realization, equality of its zero
measure with that trace, literal statistic alignment, and the original
abstract spectral-exactness conditions are supplied here.
-/

structure NonprincipalOperatorProvider
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C) where
  other : ∀ i : C.langlandsFamily.Datum,
    i ≠ M.ahvrpntExtension.principalIndex → PrincipalAHVR
  otherZeroMeasure_eq : ∀ i (hi : i ≠ M.ahvrpntExtension.principalIndex),
    (other i hi).zeroMeasure = criticalTraceMeasure (M.globalAdapter.data i)

/-- Reuse the exact registered principal object, not a second arbitrary
principal operator. -/
def familyOperator
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (O : NonprincipalOperatorProvider C M) (i : C.langlandsFamily.Datum) :
    PrincipalAHVR := by
  classical
  exact if hi : i = M.ahvrpntExtension.principalIndex then C.ahvr else O.other i hi

theorem familyOperator_principal
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (O : NonprincipalOperatorProvider C M) :
    familyOperator C M O M.ahvrpntExtension.principalIndex = C.ahvr := by
  classical
  simp [familyOperator]

theorem familyOperator_zeroMeasure_eq
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (O : NonprincipalOperatorProvider C M) (i : C.langlandsFamily.Datum) :
    (familyOperator C M O i).zeroMeasure = criticalTraceMeasure (M.globalAdapter.data i) := by
  classical
  by_cases hi : i = M.ahvrpntExtension.principalIndex
  · subst i
    rw [familyOperator_principal]
    exact M.ahvrpntExtension.principalMeasure_eq
  · simpa only [familyOperator, dif_neg hi] using O.otherZeroMeasure_eq i hi

theorem familyOperator_spectralMeasure_eq
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (O : NonprincipalOperatorProvider C M) (i : C.langlandsFamily.Datum) :
    (familyOperator C M O i).spectralMeasure = criticalTraceMeasure (M.globalAdapter.data i) :=
  (familyOperator C M O i).exactSpectralMeasure.trans (familyOperator_zeroMeasure_eq C M O i)

/-- Matching the actual frozen statistics, rather than redefining them. -/
structure CompletionStatisticAlignment
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C) : Prop where
  prime_eq : ∀ i X f, C.langlandsFamily.primeStatistic i X f = M.ahvrpntExtension.primeStatistic i X f
  zero_eq : ∀ i f, C.langlandsFamily.zeroStatistic i f =
    ∫ t : ℝ, f t ∂(criticalTraceMeasure (M.globalAdapter.data i))

/-- The actual spectral statistic of the supplied AHVR measure. -/
def operatorStatistic
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (O : NonprincipalOperatorProvider C M) (i : C.langlandsFamily.Datum)
    (f : TestFunction) : ℝ :=
  ∫ t : ℝ, f t ∂(familyOperator C M O i).spectralMeasure

theorem operatorStatistic_eq
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (O : NonprincipalOperatorProvider C M) (i : C.langlandsFamily.Datum)
    (f : TestFunction) :
    operatorStatistic C M O i f =
      ∫ t : ℝ, f t ∂(criticalTraceMeasure (M.globalAdapter.data i)) := by
  unfold operatorStatistic
  rw [familyOperator_spectralMeasure_eq]

theorem AHVR_FAMILY_PRIME_RECONSTRUCTION
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (O : NonprincipalOperatorProvider C M)
    (A : CompletionStatisticAlignment C M) (i : C.langlandsFamily.Datum)
    (f : TestFunction) :
    Tendsto (fun X : ℕ => C.langlandsFamily.primeStatistic i X f)
      atTop (𝓝 (operatorStatistic C M O i f)) := by
  simpa only [A.prime_eq, operatorStatistic_eq] using
    (AHVRPNT_FAMILY_RECONSTRUCTION M.ahvrpntExtension i f)

def completionConstructionOfAHVR
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (O : NonprincipalOperatorProvider C M)
    (A : CompletionStatisticAlignment C M) (i : C.langlandsFamily.Datum) :
    LanglandsCompletionConstruction C.langlandsFamily i where
  Hilbert := (familyOperator C M O i).Hilbert
  Operator := (familyOperator C M O i).Operator
  operator := (familyOperator C M O i).operator
  vector := (familyOperator C M O i).vector
  selfAdjointPredicate := (familyOperator C M O i).selfAdjointPredicate
  selfAdjoint := (familyOperator C M O i).selfAdjoint
  spectralStatistic := operatorStatistic C M O i
  primePowerReconstruction := AHVR_FAMILY_PRIME_RECONSTRUCTION C M O A i

/-- These fields retain the frozen abstract completion's semantics.
The supplied predicates must be separately realized as genuine operator
completeness, multiplicity preservation, and absence of extraneous spectrum;
this module does not claim that their abstract Prop types enforce that. -/
structure CompletionSpectralExactness (F : LanglandsFamily) where
  complete : F.Datum → Prop
  complete_holds : ∀ i, complete i
  multiplicityPreserving : F.Datum → Prop
  multiplicityPreserving_holds : ∀ i, multiplicityPreserving i
  noExtraneousSpectrum : F.Datum → Prop
  noExtraneousSpectrum_holds : ∀ i, noExtraneousSpectrum i

def completionResidualOfAHVR
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (O : NonprincipalOperatorProvider C M)
    (A : CompletionStatisticAlignment C M)
    (E : CompletionSpectralExactness C.langlandsFamily)
    (i : C.langlandsFamily.Datum) : CompletionResidualAt C.langlandsFamily i where
  construction := completionConstructionOfAHVR C M O A i
  exactZeroStatistic := by
    intro f
    exact (operatorStatistic_eq C M O i f).trans (A.zero_eq i f).symm
  completeness := E.complete i
  completeness_holds := E.complete_holds i
  multiplicityPreserving := E.multiplicityPreserving i
  multiplicityPreserving_holds := E.multiplicityPreserving_holds i
  noExtraneousSpectrum := E.noExtraneousSpectrum i
  noExtraneousSpectrum_holds := E.noExtraneousSpectrum_holds i

theorem AHVR_PROVIDERS_TO_COMPLETION_RESIDUAL
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (O : NonprincipalOperatorProvider C M)
    (A : CompletionStatisticAlignment C M)
    (E : CompletionSpectralExactness C.langlandsFamily) :
    LANGLANDS_COMPLETION_RESIDUAL C.langlandsFamily :=
  fun i => ⟨completionResidualOfAHVR C M O A E i⟩

theorem UNIFIED_ROOT_TO_LANGLANDS_COMPLETION_OF_AHVR
    (P : UnifiedProviders)
    (O : NonprincipalOperatorProvider P.context P.langlands)
    (A : CompletionStatisticAlignment P.context P.langlands)
    (E : CompletionSpectralExactness P.context.langlandsFamily)
    (h : UnifiedRoot P) :
    LANGLANDS_COMPLETION P.context.langlandsFamily :=
  UNIFIED_ROOT_TO_LANGLANDS_COMPLETION_OF_RESIDUAL P h
    (AHVR_PROVIDERS_TO_COMPLETION_RESIDUAL P.context P.langlands O A E)

end MasterPackage.LanglandsAHVRCompletion

#print axioms MasterPackage.LanglandsAHVRCompletion.AHVR_FAMILY_PRIME_RECONSTRUCTION
#print axioms MasterPackage.LanglandsAHVRCompletion.AHVR_PROVIDERS_TO_COMPLETION_RESIDUAL
#print axioms MasterPackage.LanglandsAHVRCompletion.UNIFIED_ROOT_TO_LANGLANDS_COMPLETION_OF_AHVR
