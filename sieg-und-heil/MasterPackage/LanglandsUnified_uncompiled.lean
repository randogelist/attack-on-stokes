import MasterPackage.LanglandsArithmeticFaces_uncompiled
import MasterPackage.LanglandsRHCoverage_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.LanglandsUnified

open LanglandsAssembly
open LanglandsAssembly.NativeImports
open PoissonLelongTopLevel
open PLSIAxiomatic
open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open CanonicalGPHVRRib
open AHVRCanonicalGPBridgeV26
open CanonicalAllSectorGPMasterV28
open MomentBKQRRib
open InterpolatingSeriesBKQRHerglotzRib
open GenuineHerglotz
open NativeCayleyMinimalAX
open LanglandsPLSICore
open LanglandsIntegration
open LanglandsArithmeticFaces
open LanglandsRHCoverage

/-! One shared master, three remaining sectors, many replacement spectral
anchors. No extra independent conjecture is placed in the master root. -/

structure GlobalZeroDominationByLocalSatake
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum) : Prop where
  dominate : ∀ D : F.Datum, ∀ ρ : ℂ, F.nontrivialZero D ρ →
    ∃ v : V, ∃ z : ℂ, satakeEulerFactor (S v) z = 0 ∧
      |ρ.re - (1 : ℝ) / 2| ≤ |z.re|

theorem GRAND_RH_OF_RAMANUJAN_AND_REVERSE_DOMINATION
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum)
    (B : GlobalZeroDominationByLocalSatake F S)
    (h : RAMANUJAN_GL S) : GRAND_RH_PLUS F := by
  intro D ρ hρ
  obtain ⟨v, z, hz, hdom⟩ := B.dominate D ρ hρ
  have hzline : z.re = 0 :=
    (SATAKE_EULER_CRITICAL_LINE_IFF_RAMANUJAN (S v)).mpr (h v) z hz
  have habs : |ρ.re - (1 : ℝ) / 2| = 0 := by
    apply le_antisymm
    · simpa [hzline] using hdom
    · exact abs_nonneg _
  exact sub_eq_zero.mp (abs_eq_zero.mp habs)

theorem UNIVERSAL_PLSI_IFF_RAMANUJAN_OF_REVERSE_DOMINATION
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (E : GrandSubfamilyEmbedding C.langlandsFamily M.universalFamily)
    (B : GlobalZeroDominationByLocalSatake C.langlandsFamily M.satake) :
    GlobalConservation M.universalAdapter ↔ RAMANUJAN_GL M.satake := by
  apply (UNIVERSAL_PLSI_IFF_GRAND_RH C M E).trans
  constructor
  · exact GRAND_RH_TO_RAMANUJAN_OF_HVR_SATAKE_COFINAL_TRANSPORT
      C.hvr C.langlandsFamily M.satake M.hvrTransport M.centralCharacterUnitary
  · exact GRAND_RH_OF_RAMANUJAN_AND_REVERSE_DOMINATION C.langlandsFamily M.satake B

def AffineReflectionRoot (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs) (P : ExplicitAHVRGPProviders U) : Prop :=
  GPTraceMomentAt
    (gpTraceDataOfHausdorff (canonicalAllSectorHausdorffData U AX P))
    .affineCorrelation ∧
  GPTraceMomentAt
    (gpTraceDataOfHausdorff (canonicalAllSectorHausdorffData U AX P))
    .goldbachReflection

theorem MASTER_ROOT_IFF_SPECTRAL_REPLACEMENT
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U) (G : GlobalPLSIAdapter U.nontrivialZero)
    (Q : Prop) (hQ : Q ↔ GlobalConservation G) :
    MASTER_PLSI_AFFINE_REFLECTION U AX P G ↔ Q ∧ AffineReflectionRoot U AX P := by
  constructor
  · intro h
    exact ⟨hQ.mpr h.1, h.2⟩
  · intro h
    exact ⟨hQ.mp h.1, h.2⟩

structure UnifiedProviders where
  context : ExactMasterContext
  langlands : ExactMasterBridgePackage context
  grandEmbedding : GrandSubfamilyEmbedding context.langlandsFamily langlands.universalFamily
  canonicalGP : ExplicitAHVRGPProviders langlands.universalFamily
  herglotz : GenuineHerglotzData
  series : BKQRHerglotzInterpolatingSeriesExpansion
    (derivedBKQRData (canonicalAllSectorHausdorffData
      langlands.universalFamily NATIVE_CAYLEY_MINIMAL_AX_INPUTS canonicalGP))
    herglotz.toHerglotzData

structure FullCoverage (P : UnifiedProviders) where
  dedekind : DedekindFamily
  dedekindEmbedding : DedekindSubfamilyEmbedding dedekind P.context.langlandsFamily
  dirichletCoverage : DirichletUniversalCoverage P.langlands.universalFamily
  dirichletAtlas : LiteralDirichletAtlas
  completedArithmetic : CompletedArithmeticExtension P.langlands.arithmeticData

def UnifiedRoot (P : UnifiedProviders) : Prop :=
  MASTER_PLSI_AFFINE_REFLECTION P.langlands.universalFamily
    NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.canonicalGP P.langlands.universalAdapter

theorem UNIFIED_ROOT_OF_SPECTRAL_ANCHOR
    (P : UnifiedProviders) (Q : Prop)
    (receive : Q → GlobalConservation P.langlands.universalAdapter)
    (hQ : Q)
    (hArithmetic : AffineReflectionRoot P.langlands.universalFamily
      NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.canonicalGP) :
    UnifiedRoot P :=
  ⟨receive hQ, hArithmetic⟩

theorem UNIFIED_ROOT_IFF_AAUR_AND_ARITHMETIC
    (P : UnifiedProviders) :
    UnifiedRoot P ↔
      GrandRHNativeAAUR.AutomorphicAAUR P.langlands.arithmeticData ∧
      AffineReflectionRoot P.langlands.universalFamily
        NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.canonicalGP :=
  MASTER_ROOT_IFF_SPECTRAL_REPLACEMENT
    P.langlands.universalFamily NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    P.canonicalGP P.langlands.universalAdapter _
    (UNIVERSAL_PLSI_IFF_AAUR P.context P.langlands P.grandEmbedding).symm

theorem UNIFIED_ROOT_IFF_COMPLETED_RH_AND_ARITHMETIC
    (P : UnifiedProviders) (X : CompletedArithmeticExtension P.langlands.arithmeticData) :
    UnifiedRoot P ↔
      GrandRHAxiomTransport.GRAND_RH_COMPLETED_ON X.universe ∧
      AffineReflectionRoot P.langlands.universalFamily
        NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.canonicalGP :=
  MASTER_ROOT_IFF_SPECTRAL_REPLACEMENT
    P.langlands.universalFamily NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    P.canonicalGP P.langlands.universalAdapter _
    (UNIVERSAL_PLSI_IFF_COMPLETED_GRAND_RH
      P.context P.langlands P.grandEmbedding X).symm

theorem UNIFIED_ROOT_OF_NATIVE_LANGLANDS_LIFT
    (P : UnifiedProviders) (A : AssemblyInput P.context.langlandsFamily)
    (hArithmetic : AffineReflectionRoot P.langlands.universalFamily
      NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.canonicalGP) :
    UnifiedRoot P :=
  ⟨NATIVE_LIFT_TO_UNIVERSAL_PLSI P.context P.langlands A, hArithmetic⟩

structure UnifiedConsequences (P : UnifiedProviders) (X : FullCoverage P) : Prop where
  master : PublicFrontdoorV31.NativeCayleyThreeSectorGPPublicClosureResultV31
    P.langlands.universalFamily P.herglotz P.canonicalGP P.series
  langlands : Nonempty (ExactMasterFormalProperties P.context P.langlands)
  arithmeticFaces : ArithmeticFaceAtlas P.context P.langlands
  dedekindRH : DEDEKIND_RH X.dedekind
  dirichletGRH : PoissonLelong.PrimitiveDirichletGRH
  riemannHypothesis : _root_.RiemannHypothesis
  textbookGRH : X.dirichletAtlas.identities.closure.textbookGRH
  finiteFactorizationGRH : X.dirichletAtlas.identities.closure.finiteDirichletFactorizationGRH
  completedGrandRH : GrandRHAxiomTransport.GRAND_RH_COMPLETED_ON X.completedArithmetic.universe

theorem SIEG_UND_HEIL_FULL_LANGLANDS_CONDITIONAL_CLOSURE
    (P : UnifiedProviders) (X : FullCoverage P) (h : UnifiedRoot P) :
    UnifiedConsequences P X := by
  have joint := SIEG_UND_HEIL_LANGLANDS_MASTER_CLOSURE
    P.context P.langlands P.grandEmbedding P.herglotz P.canonicalGP h P.series
  have hDir := UNIVERSAL_PLSI_TO_LITERAL_DIRICHLET_GRH
    P.langlands.universalFamily P.langlands.universalAdapter X.dirichletCoverage h.1
  exact
    { master := joint.1
      langlands := joint.2
      arithmeticFaces := ARITHMETIC_FACE_ATLAS P.context P.langlands P.grandEmbedding
      dedekindRH := UNIVERSAL_PLSI_TO_DEDEKIND_RH
        P.context P.langlands P.grandEmbedding X.dedekind X.dedekindEmbedding h.1
      dirichletGRH := hDir
      riemannHypothesis := LITERAL_DIRICHLET_GRH_TO_RIEMANN_HYPOTHESIS X.dirichletAtlas hDir
      textbookGRH := LITERAL_DIRICHLET_GRH_TO_TEXTBOOK_GRH X.dirichletAtlas hDir
      finiteFactorizationGRH := LITERAL_DIRICHLET_GRH_TO_FINITE_FACTORIZATION X.dirichletAtlas hDir
      completedGrandRH := (UNIVERSAL_PLSI_IFF_COMPLETED_GRAND_RH
        P.context P.langlands P.grandEmbedding X.completedArithmetic).mp h.1 }

theorem ONE_POINT_TO_LITERAL_DIRICHLET_GRH_OF_HARMONIC_LIFT
    (P : UnifiedProviders) (H : AHVRPNTOnlyAxiomAssembly.HarmonicLiftTarget) :
    PoissonLelong.PrimitiveDirichletGRH :=
  SHARP_AHVRPNT_TO_LITERAL_DIRICHLET_GRH_OF_HARMONIC_LIFT
    (SpectralSpecialisations.ONE_POINT_TO_SHARP_AHVRPNT
      ⟨P.canonicalGP.ONE_POINT_REALIZATION.endpoint⟩) H

end MasterPackage.LanglandsUnified

#print axioms MasterPackage.LanglandsUnified.UNIFIED_ROOT_IFF_AAUR_AND_ARITHMETIC
#print axioms MasterPackage.LanglandsUnified.UNIFIED_ROOT_IFF_COMPLETED_RH_AND_ARITHMETIC
#print axioms MasterPackage.LanglandsUnified.UNIFIED_ROOT_OF_NATIVE_LANGLANDS_LIFT
#print axioms MasterPackage.LanglandsUnified.UNIVERSAL_PLSI_IFF_RAMANUJAN_OF_REVERSE_DOMINATION
#print axioms MasterPackage.LanglandsUnified.SIEG_UND_HEIL_FULL_LANGLANDS_CONDITIONAL_CLOSURE
#print axioms MasterPackage.LanglandsUnified.ONE_POINT_TO_LITERAL_DIRICHLET_GRH_OF_HARMONIC_LIFT
