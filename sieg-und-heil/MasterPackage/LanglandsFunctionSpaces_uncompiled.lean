import MasterPackage.LanglandsLiteralTransport_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.LanglandsFunctionSpaces

open LanglandsAssembly
open LanglandsUnified
open NativeCayleyMinimalAX
open LanglandsLiteralTransport
open UniversalCayleyApproximateTransport

/-!
The historical HXY and principal Cayley adapters are axiom-backed aliases.
The generic receiving layer instead takes their exact predicate families
and equivalences as ordinary parameters; a separate opt-in file supplies
the historical selected adapters.
-/

structure FunctionSpaceRHAtlas where
  HXY : ℕ → ℕ → Prop
  BanachExt : Prop
  HilbertRep : Prop
  HolExt : Prop
  hxy_iff : ∀ X Y, HXY X Y ↔ _root_.RiemannHypothesis
  banach_iff : _root_.RiemannHypothesis ↔ BanachExt
  hilbert_iff : _root_.RiemannHypothesis ↔ HilbertRep
  hol_iff : _root_.RiemannHypothesis ↔ HolExt

structure PrincipalCayleyRHAtlas where
  GolPhiZeroLoss : Prop
  ZetaZeroLoss : Prop
  Saturation : Prop
  UnitEnergy : Prop
  golphi_iff : GolPhiZeroLoss ↔ _root_.RiemannHypothesis
  zeta_iff : ZetaZeroLoss ↔ _root_.RiemannHypothesis
  saturation_iff : Saturation ↔ _root_.RiemannHypothesis
  energy_iff : UnitEnergy ↔ _root_.RiemannHypothesis

inductive PrincipalRHFace
  | hxy (X Y : ℕ)
  | banach
  | hilbert
  | holomorphic
  | golphiCayley
  | zetaCayley
  | saturation
  | unitEnergy
  deriving DecidableEq

def PrincipalRHFace.statement (A : FunctionSpaceRHAtlas)
    (B : PrincipalCayleyRHAtlas) : PrincipalRHFace → Prop
  | .hxy X Y => A.HXY X Y
  | .banach => A.BanachExt
  | .hilbert => A.HilbertRep
  | .holomorphic => A.HolExt
  | .golphiCayley => B.GolPhiZeroLoss
  | .zetaCayley => B.ZetaZeroLoss
  | .saturation => B.Saturation
  | .unitEnergy => B.UnitEnergy

theorem PRINCIPAL_RH_IFF_FACE
    (A : FunctionSpaceRHAtlas) (B : PrincipalCayleyRHAtlas) (f : PrincipalRHFace) :
    _root_.RiemannHypothesis ↔ f.statement A B := by
  cases f with
  | hxy X Y => exact (A.hxy_iff X Y).symm
  | banach => exact A.banach_iff
  | hilbert => exact A.hilbert_iff
  | holomorphic => exact A.hol_iff
  | golphiCayley => exact B.golphi_iff.symm
  | zetaCayley => exact B.zeta_iff.symm
  | saturation => exact B.saturation_iff.symm
  | unitEnergy => exact B.energy_iff.symm

theorem UNIFIED_ROOT_TO_ALL_PRINCIPAL_RH_FACES
    (P : UnifiedProviders) (X : FullCoverage P)
    (A : FunctionSpaceRHAtlas) (B : PrincipalCayleyRHAtlas)
    (h : UnifiedRoot P) :
    ∀ f : PrincipalRHFace, f.statement A B := by
  intro f
  exact (PRINCIPAL_RH_IFF_FACE A B f).mp
    (SIEG_UND_HEIL_FULL_LANGLANDS_CONDITIONAL_CLOSURE P X h).riemannHypothesis

theorem UNIFIED_ROOT_IFF_PRINCIPAL_FACE_AND_ARITHMETIC
    (P : UnifiedProviders) (X : FullCoverage P)
    (A : FunctionSpaceRHAtlas) (B : PrincipalCayleyRHAtlas)
    (f : PrincipalRHFace) (c : ℝ)
    (R : ApproximateCayleyDomination P.langlands.universalFamily literalDirichletFamily c)
    (lift : X.dirichletAtlas.identities.frontier.generalizedCayleyLift) :
    UnifiedRoot P ↔ f.statement A B ∧
      AffineReflectionRoot P.langlands.universalFamily
        NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.canonicalGP := by
  have h := UNIFIED_ROOT_IFF_RH_AND_ARITHMETIC P X c R lift
  have hf := PRINCIPAL_RH_IFF_FACE A B f
  constructor
  · intro hm
    exact ⟨hf.mp (h.mp hm).1, (h.mp hm).2⟩
  · intro hm
    exact h.mpr ⟨hf.mpr hm.1, hm.2⟩

theorem H00_IFF_ALL_HXY (A : FunctionSpaceRHAtlas) :
    A.HXY 0 0 ↔ ∀ X Y, A.HXY X Y := by
  constructor
  · intro h X Y
    exact (A.hxy_iff X Y).mpr ((A.hxy_iff 0 0).mp h)
  · intro h
    exact h 0 0

end MasterPackage.LanglandsFunctionSpaces

#print axioms MasterPackage.LanglandsFunctionSpaces.PRINCIPAL_RH_IFF_FACE
#print axioms MasterPackage.LanglandsFunctionSpaces.UNIFIED_ROOT_TO_ALL_PRINCIPAL_RH_FACES
#print axioms MasterPackage.LanglandsFunctionSpaces.UNIFIED_ROOT_IFF_PRINCIPAL_FACE_AND_ARITHMETIC
