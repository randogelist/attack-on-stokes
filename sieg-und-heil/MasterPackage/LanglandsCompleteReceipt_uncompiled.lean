import MasterPackage.LanglandsFunctionSpaces_uncompiled
import MasterPackage.LanglandsAHVRCompletion_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.LanglandsCompleteReceipt

open LanglandsAssembly
open LanglandsUnified
open LanglandsFunctionSpaces
open LanglandsAHVRCompletion
open LanglandsRoundtrip

/-! All attached consequences in one opt-in logical root, with the original
completion's remaining providers separate. No new conjecture is an AX input. -/

structure CompleteLogicalProviders (P : UnifiedProviders) where
  coverage : FullCoverage P
  functionSpaces : FunctionSpaceRHAtlas
  principalCayley : PrincipalCayleyRHAtlas
  operators : NonprincipalOperatorProvider P.context P.langlands
  statistics : CompletionStatisticAlignment P.context P.langlands
  spectralExactness : CompletionSpectralExactness P.context.langlandsFamily

structure CompleteLogicalConsequences
    (P : UnifiedProviders) (Q : CompleteLogicalProviders P) : Prop where
  unified : UnifiedConsequences P Q.coverage
  principalFaces : ∀ f : PrincipalRHFace, f.statement Q.functionSpaces Q.principalCayley
  completion : LANGLANDS_COMPLETION P.context.langlandsFamily

theorem COMPLETE_LOGICAL_CLOSURE
    (P : UnifiedProviders) (Q : CompleteLogicalProviders P)
    (h : UnifiedRoot P) :
    CompleteLogicalConsequences P Q where
  unified := SIEG_UND_HEIL_FULL_LANGLANDS_CONDITIONAL_CLOSURE P Q.coverage h
  principalFaces := UNIFIED_ROOT_TO_ALL_PRINCIPAL_RH_FACES P Q.coverage
    Q.functionSpaces Q.principalCayley h
  completion := UNIFIED_ROOT_TO_LANGLANDS_COMPLETION_OF_AHVR P
    Q.operators Q.statistics Q.spectralExactness h

theorem UNIFIED_ROOT_IFF_COMPLETE_LOGICAL_CONSEQUENCES
    (P : UnifiedProviders) (Q : CompleteLogicalProviders P) :
    UnifiedRoot P ↔ CompleteLogicalConsequences P Q :=
  ⟨COMPLETE_LOGICAL_CLOSURE P Q,
    fun h => (UNIFIED_ROOT_IFF_FULL_CONSEQUENCES P Q.coverage).mpr h.unified⟩

end MasterPackage.LanglandsCompleteReceipt

#print axioms MasterPackage.LanglandsCompleteReceipt.COMPLETE_LOGICAL_CLOSURE
#print axioms MasterPackage.LanglandsCompleteReceipt.UNIFIED_ROOT_IFF_COMPLETE_LOGICAL_CONSEQUENCES
