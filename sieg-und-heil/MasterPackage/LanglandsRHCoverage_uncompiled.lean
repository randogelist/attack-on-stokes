import MasterPackage.LanglandsIntegration_uncompiled
import LanglandsAssembly.NativeImports
import LanglandsAssembly.Assembly
import LanglandsAssembly.AHVRPNTMovingAbelDiscreteReadoutClosure
import LanglandsAssembly.AHVRPNTTwoAnalyticGRHTarget

set_option autoImplicit false
noncomputable section

namespace MasterPackage.LanglandsRHCoverage

open LanglandsAssembly
open LanglandsAssembly.NativeImports
open PoissonLelongTopLevel
open LanglandsIntegration

/-! Restriction is a zero-preserving map, not an assumed RH implication.
Reverse generalization, actual universe coverage and the stronger constructive
completion are separate explicit fields. -/

structure DirichletUniversalCoverage (U : UniversalCompletedLFamily) where
  embed : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → U.Object
  zero_preserving : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (ρ : ℂ), 0 < ρ.re → ρ.re < 1 →
    DirichletCharacter.LFunction χ ρ = 0 →
      U.nontrivialZero (embed q χ hp) ρ

theorem UNIVERSAL_PLSI_TO_LITERAL_DIRICHLET_GRH
    (U : UniversalCompletedLFamily) (G : GlobalPLSIAdapter U.nontrivialZero)
    (B : DirichletUniversalCoverage U) (h : GlobalConservation G) :
    PoissonLelong.PrimitiveDirichletGRH := by
  have hU := (PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH U G).mp h
  intro q _ χ hp ρ hlo hhi hz
  exact hU (B.embed q χ hp) ρ (B.zero_preserving q χ hp ρ hlo hhi hz)

structure LiteralDirichletAtlas where
  identities : DirichletIdentityPackage
  primitive_exact : identities.closure.primitiveGRH ↔ PoissonLelong.PrimitiveDirichletGRH

theorem LITERAL_DIRICHLET_GRH_TO_RIEMANN_HYPOTHESIS
    (I : LiteralDirichletAtlas) (h : PoissonLelong.PrimitiveDirichletGRH) :
    _root_.RiemannHypothesis :=
  I.identities.closure.primitiveGRH_to_nativeRH (I.primitive_exact.mpr h)

theorem LITERAL_DIRICHLET_GRH_TO_TEXTBOOK_GRH
    (I : LiteralDirichletAtlas) (h : PoissonLelong.PrimitiveDirichletGRH) :
    I.identities.closure.textbookGRH :=
  I.identities.closure.primitiveGRH_iff_textbookGRH.mp (I.primitive_exact.mpr h)

theorem LITERAL_DIRICHLET_GRH_TO_FINITE_FACTORIZATION
    (I : LiteralDirichletAtlas) (h : PoissonLelong.PrimitiveDirichletGRH) :
    I.identities.closure.finiteDirichletFactorizationGRH :=
  I.identities.closure.primitiveGRH_iff_finiteFactorizationGRH.mp
    (I.primitive_exact.mpr h)

theorem RIEMANN_HYPOTHESIS_IFF_LITERAL_DIRICHLET_GRH
    (I : LiteralDirichletAtlas)
    (lift : I.identities.frontier.generalizedCayleyLift) :
    _root_.RiemannHypothesis ↔ PoissonLelong.PrimitiveDirichletGRH :=
  (RH_IFF_PRIMITIVE_DIRICHLET_GRH I.identities lift).trans I.primitive_exact

theorem UNIVERSAL_PLSI_TO_DEDEKIND_RH
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (E : GrandSubfamilyEmbedding C.langlandsFamily M.universalFamily)
    (K : DedekindFamily) (B : DedekindSubfamilyEmbedding K C.langlandsFamily)
    (h : GlobalConservation M.universalAdapter) : DEDEKIND_RH K :=
  GRAND_RH_PLUS_TO_DEDEKIND_RH B
    ((UNIVERSAL_PLSI_IFF_GRAND_RH C M E).mp h)

theorem DEDEKIND_RH_TO_UNIVERSAL_PLSI
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (K : DedekindFamily)
    (R : DedekindForwardRoute C.cayleyIdentities K C.langlandsFamily)
    (h : DEDEKIND_RH K) : GlobalConservation M.universalAdapter := by
  have hGrand := DEDEKIND_ROUTE_TO_GRAND_RH_PLUS
    ({ dedekindFamily := K, langlandsFamily := C.langlandsFamily,
       route := R } : DedekindRouteConditions C.cayleyIdentities) h
  exact (PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH
    M.universalFamily M.universalAdapter).mpr
    (_root_.LanglandsAssembly.GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS
      C.cayleyIdentities M.grandToUniversalTransport hGrand)

theorem DEDEKIND_RH_IFF_UNIVERSAL_PLSI
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (E : GrandSubfamilyEmbedding C.langlandsFamily M.universalFamily)
    (K : DedekindFamily) (B : DedekindSubfamilyEmbedding K C.langlandsFamily)
    (R : DedekindForwardRoute C.cayleyIdentities K C.langlandsFamily) :
    DEDEKIND_RH K ↔ GlobalConservation M.universalAdapter :=
  ⟨DEDEKIND_RH_TO_UNIVERSAL_PLSI C M K R,
    UNIVERSAL_PLSI_TO_DEDEKIND_RH C M E K B⟩

/-- The original constructive completion is a stronger sufficient spectral
anchor. Its witness is supplied, never derived from RH or PLSI alone. -/
theorem LANGLANDS_COMPLETION_TO_UNIVERSAL_PLSI
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (h : LANGLANDS_COMPLETION C.langlandsFamily) :
    GlobalConservation M.universalAdapter :=
  (PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH
    M.universalFamily M.universalAdapter).mpr
    (_root_.LanglandsAssembly.GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS
      C.cayleyIdentities M.grandToUniversalTransport
      (LANGLANDS_COMPLETION_TO_GRAND_RH_PLUS h))

theorem NATIVE_LIFT_TO_UNIVERSAL_PLSI
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (A : AssemblyInput C.langlandsFamily) :
    GlobalConservation M.universalAdapter :=
  LANGLANDS_COMPLETION_TO_UNIVERSAL_PLSI C M
    (QQRH_HVR_AHVR_AHVRPNT_TO_LANGLANDS_COMPLETION A)

/-! Explicit arithmetic version of the one-target AHVRPNT route. The existing
selected theorem uses ahvrpntUnconditional. Here the actual sharp law
is an argument, so the Sieg und Heil one-point exit can supply it. -/
open AHVRPNTSharpCutoff
open AHVRPNTOnlyGRHCore
open AHVRPNTOnlyCompletionBridgeClosure
open AHVRPNTFixedTailEventualClosure
open AHVRPNTMovingAbelDiscreteReadoutClosure

theorem SHARP_AHVRPNT_TO_LITERAL_DIRICHLET_GRH_OF_HARMONIC_LIFT
    (R : AHVRPNT_UNCONDITIONAL)
    (H : AHVRPNTOnlyAxiomAssembly.HarmonicLiftTarget) :
    PoissonLelong.PrimitiveDirichletGRH := by
  apply RIGHT_ZERO_EXCLUSION_TO_PRIMITIVE_DIRICHLET_GRH primitiveCompletionBridge
  intro q _ χ hp
  have hL1 : LocalL1Bound χ :=
    AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS_NATIVE_DUALITY χ (R q χ hp)
  have hSub : SubpolynomialCancellation χ :=
    MOVING_ABSCISSA_CANCELLATION_TRANSFER
      χ (MOVING_ABEL_TARGET_NATIVE q χ hp) hL1
  have hCauchy : FixedAbscissaCauchy χ :=
    SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY_NATIVE χ hSub
  obtain ⟨W⟩ := (H q χ hp) hCauchy
  exact HARMONIC_EXTENSION_TO_ZERO_EXCLUSION
    (completion χ) W.extension (completion_differentiable χ)
    (completion_two_ne_zero χ) W.analytic W.euler_identity

end MasterPackage.LanglandsRHCoverage

#print axioms MasterPackage.LanglandsRHCoverage.UNIVERSAL_PLSI_TO_LITERAL_DIRICHLET_GRH
#print axioms MasterPackage.LanglandsRHCoverage.DEDEKIND_RH_IFF_UNIVERSAL_PLSI
#print axioms MasterPackage.LanglandsRHCoverage.NATIVE_LIFT_TO_UNIVERSAL_PLSI
#print axioms MasterPackage.LanglandsRHCoverage.SHARP_AHVRPNT_TO_LITERAL_DIRICHLET_GRH_OF_HARMONIC_LIFT
