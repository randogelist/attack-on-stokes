import MasterPackage.LanglandsSpectralReplacement_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.LanglandsRoundtrip

open LanglandsAssembly
open PoissonLelongTopLevel
open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open CanonicalAllSectorGPMasterV28
open NativeCayleyMinimalAX
open LanglandsPLSICore
open LanglandsUnified
open LanglandsRHCoverage
open LanglandsCompletionResidual
open LanglandsSpectralReplacement

/-! Recover the root from the literal public result, not from the weaker
conjunction of challenger propositions alone. -/

theorem UNIFIED_ROOT_OF_PUBLIC_CLOSURE
    (P : UnifiedProviders)
    (h : PublicFrontdoorV31.NativeCayleyThreeSectorGPPublicClosureResultV31
      P.langlands.universalFamily P.herglotz P.canonicalGP P.series) :
    UnifiedRoot P := by
  have hAHVR : MASTER_FORMULATION_AHVR_MINIMAL
      P.langlands.universalFamily NATIVE_CAYLEY_MINIMAL_AX_INPUTS :=
    h.closure.closure.closure.masterPackage.1
  have hGP := (MASTER_AHVR_IFF_CANONICAL_GP
    P.langlands.universalFamily NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.canonicalGP).mp hAHVR
  exact ⟨(CANONICAL_ZERO_LINE_GP_IFF_UNIVERSAL_PLSI
      P.langlands.universalFamily NATIVE_CAYLEY_MINIMAL_AX_INPUTS
      P.canonicalGP P.langlands.universalAdapter).mp (hGP .zeroLine),
    hGP .affineCorrelation, hGP .goldbachReflection⟩

theorem UNIFIED_ROOT_IFF_FULL_CONSEQUENCES
    (P : UnifiedProviders) (X : FullCoverage P) :
    UnifiedRoot P ↔ UnifiedConsequences P X :=
  ⟨SIEG_UND_HEIL_FULL_LANGLANDS_CONDITIONAL_CLOSURE P X,
    fun h => UNIFIED_ROOT_OF_PUBLIC_CLOSURE P h.master⟩

theorem FULL_CONSEQUENCES_IFF_CORE_FACE_AND_ARITHMETIC
    (P : UnifiedProviders) (X : FullCoverage P) (f : CoreSpectralFace) :
    UnifiedConsequences P X ↔ f.statement P ∧
      AffineReflectionRoot P.langlands.universalFamily
        NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.canonicalGP :=
  (UNIFIED_ROOT_IFF_FULL_CONSEQUENCES P X).symm.trans
    (UNIFIED_ROOT_IFF_CORE_SPECTRAL_FACE_AND_ARITHMETIC P f)

theorem FULL_CONSEQUENCES_WITH_COMPLETION_IFF_MASTER_WITH_RESIDUAL
    (P : UnifiedProviders) (X : FullCoverage P) :
    (UnifiedConsequences P X ∧ LANGLANDS_COMPLETION P.context.langlandsFamily) ↔
      UnifiedRoot P ∧ LANGLANDS_COMPLETION_RESIDUAL P.context.langlandsFamily := by
  constructor
  · intro h
    exact ⟨UNIFIED_ROOT_OF_PUBLIC_CLOSURE P h.1.master,
      ((LANGLANDS_COMPLETION_IFF_GRAND_RH_AND_RESIDUAL P.context.langlandsFamily).mp h.2).2⟩
  · intro h
    exact ⟨SIEG_UND_HEIL_FULL_LANGLANDS_CONDITIONAL_CLOSURE P X h.1,
      UNIFIED_ROOT_TO_LANGLANDS_COMPLETION_OF_RESIDUAL P h.1 h.2⟩

theorem UNIFIED_ROOT_TO_DIRICHLET_PLSI
    (P : UnifiedProviders) (X : FullCoverage P)
    (H : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → PoissonLelong.DirichletHarness χ)
    (h : UnifiedRoot P) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive),
      PoissonLelong.SpectralConservation (H q χ hp).data :=
  (PoissonLelong.PLSI_SPECTRAL_CONSERVATION_IFF_PRIMITIVE_DIRICHLET_GRH H).mpr
    (UNIVERSAL_PLSI_TO_LITERAL_DIRICHLET_GRH
      P.langlands.universalFamily P.langlands.universalAdapter X.dirichletCoverage h.1)

end MasterPackage.LanglandsRoundtrip

#print axioms MasterPackage.LanglandsRoundtrip.UNIFIED_ROOT_IFF_FULL_CONSEQUENCES
#print axioms MasterPackage.LanglandsRoundtrip.FULL_CONSEQUENCES_IFF_CORE_FACE_AND_ARITHMETIC
#print axioms MasterPackage.LanglandsRoundtrip.FULL_CONSEQUENCES_WITH_COMPLETION_IFF_MASTER_WITH_RESIDUAL
