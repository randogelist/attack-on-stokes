import MasterPackage.LanglandsUnified_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.LanglandsCompletionResidual

open LanglandsAssembly
open LanglandsUnified
open LanglandsIntegration
open LanglandsRHCoverage
open NativeCayleyMinimalAX

/-! Factor the original abstract completion witness into zero geometry and
the remaining constructive fields, without changing its meaning. -/

structure CompletionResidualAt (F : LanglandsFamily) (D : F.Datum) where
  construction : LanglandsCompletionConstruction F D
  exactZeroStatistic : ∀ f : TestFunction,
    construction.spectralStatistic f = F.zeroStatistic D f
  completeness : Prop
  completeness_holds : completeness
  multiplicityPreserving : Prop
  multiplicityPreserving_holds : multiplicityPreserving
  noExtraneousSpectrum : Prop
  noExtraneousSpectrum_holds : noExtraneousSpectrum

def LANGLANDS_COMPLETION_RESIDUAL (F : LanglandsFamily) : Prop :=
  ∀ D : F.Datum, Nonempty (CompletionResidualAt F D)

def residualOfWitness {F : LanglandsFamily} {D : F.Datum}
    (W : LanglandsCompletionWitness F D) : CompletionResidualAt F D where
  construction := W.construction
  exactZeroStatistic := W.identification.exactZeroStatistic
  completeness := W.identification.completeness
  completeness_holds := W.identification.completeness_holds
  multiplicityPreserving := W.identification.multiplicityPreserving
  multiplicityPreserving_holds := W.identification.multiplicityPreserving_holds
  noExtraneousSpectrum := W.identification.noExtraneousSpectrum
  noExtraneousSpectrum_holds := W.identification.noExtraneousSpectrum_holds

def witnessOfResidualAndGrandRH {F : LanglandsFamily} {D : F.Datum}
    (R : CompletionResidualAt F D) (hGrand : GRAND_RH_PLUS F) :
    LanglandsCompletionWitness F D where
  construction := R.construction
  identification :=
    { exactZeroStatistic := R.exactZeroStatistic
      zeroSpectralRepresentation := by
        intro ρ hρ
        refine ⟨ρ.im, ?_⟩
        apply Complex.ext
        · exact (hGrand D ρ hρ).trans (criticalPoint_re ρ.im).symm
        · simp [criticalPoint, Complex.mul_im]
      completeness := R.completeness
      completeness_holds := R.completeness_holds
      multiplicityPreserving := R.multiplicityPreserving
      multiplicityPreserving_holds := R.multiplicityPreserving_holds
      noExtraneousSpectrum := R.noExtraneousSpectrum
      noExtraneousSpectrum_holds := R.noExtraneousSpectrum_holds }

theorem LANGLANDS_COMPLETION_IFF_GRAND_RH_AND_RESIDUAL
    (F : LanglandsFamily) :
    LANGLANDS_COMPLETION F ↔ GRAND_RH_PLUS F ∧ LANGLANDS_COMPLETION_RESIDUAL F := by
  constructor
  · intro h
    refine ⟨LANGLANDS_COMPLETION_III h, ?_⟩
    intro D
    rcases h D with ⟨W⟩
    exact ⟨residualOfWitness W⟩
  · intro h D
    rcases h.2 D with ⟨R⟩
    exact ⟨witnessOfResidualAndGrandRH R h.1⟩

theorem RESIDUAL_TO_LANGLANDS_COMPLETION_I
    (F : LanglandsFamily) (h : LANGLANDS_COMPLETION_RESIDUAL F) :
    LANGLANDS_COMPLETION_I F := by
  intro D
  rcases h D with ⟨R⟩
  exact ⟨R.construction⟩

theorem UNIFIED_ROOT_TO_LANGLANDS_COMPLETION_OF_RESIDUAL
    (P : UnifiedProviders) (h : UnifiedRoot P)
    (R : LANGLANDS_COMPLETION_RESIDUAL P.context.langlandsFamily) :
    LANGLANDS_COMPLETION P.context.langlandsFamily :=
  (LANGLANDS_COMPLETION_IFF_GRAND_RH_AND_RESIDUAL P.context.langlandsFamily).mpr
    ⟨(UNIVERSAL_PLSI_IFF_GRAND_RH P.context P.langlands P.grandEmbedding).mp h.1, R⟩

theorem MASTER_WITH_RESIDUAL_IFF_COMPLETION_AND_ARITHMETIC
    (P : UnifiedProviders) :
    (UnifiedRoot P ∧ LANGLANDS_COMPLETION_RESIDUAL P.context.langlandsFamily) ↔
      LANGLANDS_COMPLETION P.context.langlandsFamily ∧
        AffineReflectionRoot P.langlands.universalFamily
          NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.canonicalGP := by
  constructor
  · intro h
    exact ⟨UNIFIED_ROOT_TO_LANGLANDS_COMPLETION_OF_RESIDUAL P h.1 h.2, h.1.2⟩
  · intro h
    exact ⟨⟨LANGLANDS_COMPLETION_TO_UNIVERSAL_PLSI P.context P.langlands h.1, h.2⟩,
      ((LANGLANDS_COMPLETION_IFF_GRAND_RH_AND_RESIDUAL P.context.langlandsFamily).mp h.1).2⟩

end MasterPackage.LanglandsCompletionResidual

#print axioms MasterPackage.LanglandsCompletionResidual.LANGLANDS_COMPLETION_IFF_GRAND_RH_AND_RESIDUAL
#print axioms MasterPackage.LanglandsCompletionResidual.MASTER_WITH_RESIDUAL_IFF_COMPLETION_AND_ARITHMETIC
