import MasterPackage.LanglandsRoundtrip_uncompiled
import MasterPackage.UniversalCayleyApproximateTransport
import MasterPackage.UniversalCayleyArtinOrderBridge

set_option autoImplicit false
noncomputable section

namespace MasterPackage.LanglandsLiteralTransport

open LanglandsAssembly
open PoissonLelongTopLevel
open LanglandsUnified
open LanglandsRHCoverage
open NativeCayleyMinimalAX
open UniversalCayleyDefectSupremum
open UniversalCayleyApproximateTransport
open UniversalCayleyArtinOrderBridge

/-!
Re-encode literal primitive Dirichlet characters as a universal family.
Reuse the existing quantitative Cayley-defect transport with no new
zero-location axiom or abstract GRH proposition substituted for the literal law.
-/

structure PrimitiveDirichletDatum where
  modulus : ℕ
  modulus_ne_zero : modulus ≠ 0
  character : DirichletCharacter ℂ modulus
  primitive : character.IsPrimitive

def PrimitiveDirichletDatum.isZero (D : PrimitiveDirichletDatum) (ρ : ℂ) : Prop := by
  letI : NeZero D.modulus := ⟨D.modulus_ne_zero⟩
  exact 0 < ρ.re ∧ ρ.re < 1 ∧ DirichletCharacter.LFunction D.character ρ = 0

def literalDirichletFamily : UniversalCompletedLFamily where
  Object := PrimitiveDirichletDatum
  nontrivialZero := PrimitiveDirichletDatum.isZero

theorem LITERAL_DIRICHLET_FAMILY_RH_IFF_GRH :
    UNIVERSAL_RH_PLUS literalDirichletFamily ↔ PoissonLelong.PrimitiveDirichletGRH := by
  constructor
  · intro h q _ χ hp ρ hlo hhi hz
    let D : PrimitiveDirichletDatum := ⟨q, NeZero.ne q, χ, hp⟩
    exact h D ρ (show D.isZero ρ from ⟨hlo, hhi, hz⟩)
  · intro h D ρ hz
    letI : NeZero D.modulus := ⟨D.modulus_ne_zero⟩
    change D.isZero ρ at hz
    rcases hz with ⟨hlo, hhi, hzero⟩
    exact h D.modulus D.character D.primitive ρ hlo hhi hzero

theorem LITERAL_GRH_IFF_DIRICHLET_DEFECT_SUP_ZERO :
    PoissonLelong.PrimitiveDirichletGRH ↔ universalCayleyDefectSup literalDirichletFamily = 0 :=
  LITERAL_DIRICHLET_FAMILY_RH_IFF_GRH.symm.trans
    (UNIVERSAL_RH_IFF_CAYLEY_DEFECT_SUP_ZERO literalDirichletFamily)

/-- The forward Dirichlet inclusion controls the entire bounded scalar defect,
without assuming any RH statement. -/
theorem DIRICHLET_DEFECT_SUP_LE_UNIVERSAL
    (U : UniversalCompletedLFamily) (B : DirichletUniversalCoverage U) :
    universalCayleyDefectSup literalDirichletFamily ≤ universalCayleyDefectSup U := by
  apply (universalCayleyDefectSup_le_iff literalDirichletFamily
    (universalCayleyDefectSup U)).mpr
  refine ⟨universalCayleyDefectSup_nonneg U, ?_⟩
  intro D ρ hz
  letI : NeZero D.modulus := ⟨D.modulus_ne_zero⟩
  change D.isZero ρ at hz
  rcases hz with ⟨hlo, hhi, hzero⟩
  exact defect_le_universalSup U (B.embed D.modulus D.character D.primitive) ρ
    (B.zero_preserving D.modulus D.character D.primitive ρ hlo hhi hzero)

/-- Reverse quantitative transport is explicit and can use a fixed c.
Unlike a bare RH implication, a specified finite constant controls the defect. -/
theorem UNIVERSAL_DEFECT_SUP_LE_DIRICHLET_OF_APPROXIMATE_TRANSPORT
    (U : UniversalCompletedLFamily) (c : ℝ)
    (R : ApproximateCayleyDomination U literalDirichletFamily c) :
    universalCayleyDefectSup U ≤ c * universalCayleyDefectSup literalDirichletFamily :=
  CAYLEY_SUP_LE_OF_APPROXIMATE_DOMINATION U literalDirichletFamily c R

theorem UNIVERSAL_PLSI_IFF_LITERAL_GRH_OF_APPROXIMATE_TRANSPORT
    (U : UniversalCompletedLFamily) (G : GlobalPLSIAdapter U.nontrivialZero)
    (B : DirichletUniversalCoverage U) (c : ℝ)
    (R : ApproximateCayleyDomination U literalDirichletFamily c) :
    GlobalConservation G ↔ PoissonLelong.PrimitiveDirichletGRH := by
  constructor
  · exact UNIVERSAL_PLSI_TO_LITERAL_DIRICHLET_GRH U G B
  · intro h
    apply (PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH U G).mpr
    exact UNIVERSAL_RH_OF_APPROXIMATE_DOMINATION U literalDirichletFamily c R
      (LITERAL_DIRICHLET_FAMILY_RH_IFF_GRH.mpr h)

theorem UNIVERSAL_DEFECT_SUP_EQ_DIRICHLET_OF_UNIT_TRANSPORT
    (U : UniversalCompletedLFamily) (B : DirichletUniversalCoverage U)
    (R : ApproximateCayleyDomination U literalDirichletFamily 1) :
    universalCayleyDefectSup U = universalCayleyDefectSup literalDirichletFamily := by
  apply le_antisymm
  · simpa only [one_mul] using
      (UNIVERSAL_DEFECT_SUP_LE_DIRICHLET_OF_APPROXIMATE_TRANSPORT U 1 R)
  · exact DIRICHLET_DEFECT_SUP_LE_UNIVERSAL U B

theorem UNIFIED_ROOT_IFF_CAYLEY_DEFECT_SUP_ZERO_AND_ARITHMETIC
    (P : UnifiedProviders) :
    UnifiedRoot P ↔ universalCayleyDefectSup P.langlands.universalFamily = 0 ∧
      AffineReflectionRoot P.langlands.universalFamily
        NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.canonicalGP :=
  MASTER_ROOT_IFF_SPECTRAL_REPLACEMENT
    P.langlands.universalFamily NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    P.canonicalGP P.langlands.universalAdapter _
    ((PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH
      P.langlands.universalFamily P.langlands.universalAdapter).trans
      (UNIVERSAL_RH_IFF_CAYLEY_DEFECT_SUP_ZERO P.langlands.universalFamily)).symm

theorem UNIFIED_ROOT_IFF_LITERAL_GRH_AND_ARITHMETIC
    (P : UnifiedProviders) (X : FullCoverage P) (c : ℝ)
    (R : ApproximateCayleyDomination P.langlands.universalFamily literalDirichletFamily c) :
    UnifiedRoot P ↔ PoissonLelong.PrimitiveDirichletGRH ∧
      AffineReflectionRoot P.langlands.universalFamily
        NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.canonicalGP :=
  MASTER_ROOT_IFF_SPECTRAL_REPLACEMENT
    P.langlands.universalFamily NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    P.canonicalGP P.langlands.universalAdapter _
    (UNIVERSAL_PLSI_IFF_LITERAL_GRH_OF_APPROXIMATE_TRANSPORT
      P.langlands.universalFamily P.langlands.universalAdapter X.dirichletCoverage c R).symm

theorem UNIFIED_ROOT_IFF_RH_AND_ARITHMETIC
    (P : UnifiedProviders) (X : FullCoverage P) (c : ℝ)
    (R : ApproximateCayleyDomination P.langlands.universalFamily literalDirichletFamily c)
    (lift : X.dirichletAtlas.identities.frontier.generalizedCayleyLift) :
    UnifiedRoot P ↔ _root_.RiemannHypothesis ∧
      AffineReflectionRoot P.langlands.universalFamily
        NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.canonicalGP :=
  MASTER_ROOT_IFF_SPECTRAL_REPLACEMENT
    P.langlands.universalFamily NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    P.canonicalGP P.langlands.universalAdapter _
    ((RIEMANN_HYPOTHESIS_IFF_LITERAL_DIRICHLET_GRH X.dirichletAtlas lift).trans
      (UNIVERSAL_PLSI_IFF_LITERAL_GRH_OF_APPROXIMATE_TRANSPORT
        P.langlands.universalFamily P.langlands.universalAdapter X.dirichletCoverage c R).symm)

theorem UNIFIED_ROOT_OF_DEDEKIND_APPROXIMATE_TRANSPORT
    (P : UnifiedProviders) (K : DedekindFamily) (c : ℝ)
    (R : ApproximateCayleyDomination P.langlands.universalFamily (dedekindAsUniversal K) c)
    (hK : DEDEKIND_RH K)
    (hArithmetic : AffineReflectionRoot P.langlands.universalFamily
      NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.canonicalGP) :
    UnifiedRoot P :=
  ⟨(PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH
      P.langlands.universalFamily P.langlands.universalAdapter).mpr
      (DEDEKIND_RH_TO_UNIVERSAL_RH_OF_APPROXIMATE_DOMINATION
        K P.langlands.universalFamily c R hK), hArithmetic⟩

theorem UNIFIED_ROOT_OF_STARK_AND_ARTIN_COVER
    (P : UnifiedProviders) (K : DedekindFamily) (A : UniversalCompletedLFamily)
    (O : ArtinOrderRealization K A) (S : StarkOrderSupply K A O)
    (B : ArtinUniversalZeroCover A P.langlands.universalFamily)
    (hK : DEDEKIND_RH K)
    (hArithmetic : AffineReflectionRoot P.langlands.universalFamily
      NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.canonicalGP) :
    UnifiedRoot P :=
  ⟨(PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH
      P.langlands.universalFamily P.langlands.universalAdapter).mpr
      (DEDEKIND_RH_TO_UNIVERSAL_RH_OF_STARK_AND_ARTIN_COVER
        K A P.langlands.universalFamily O S B hK), hArithmetic⟩

end MasterPackage.LanglandsLiteralTransport

#print axioms MasterPackage.LanglandsLiteralTransport.LITERAL_DIRICHLET_FAMILY_RH_IFF_GRH
#print axioms MasterPackage.LanglandsLiteralTransport.DIRICHLET_DEFECT_SUP_LE_UNIVERSAL
#print axioms MasterPackage.LanglandsLiteralTransport.UNIVERSAL_DEFECT_SUP_EQ_DIRICHLET_OF_UNIT_TRANSPORT
#print axioms MasterPackage.LanglandsLiteralTransport.UNIFIED_ROOT_IFF_RH_AND_ARITHMETIC
#print axioms MasterPackage.LanglandsLiteralTransport.UNIFIED_ROOT_OF_STARK_AND_ARTIN_COVER
