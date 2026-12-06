import OddZetaConditional.PrimitiveDirichletLaguerreBounds
import OddZetaConditional.CanonicalPrimeContentClosure
import OddZetaConditional.OddZetaUniformStructuralClosure

/-!
# Primitive Dirichlet GRH to canonical odd-zeta admission through adelic content

This module makes the selected research chain literal:

  PrimitiveDirichletGRH
    -> characterwise finite prime-Laguerre bounds
    -> archimedean canonical cross-heights
    -> finite-place prime-power content
    -> CONJECTURE_ZETA_ODD
    -> irrationality of every actual odd zeta value.

The first, fourth, and fifth arrows are proved from existing project theorems
and exact integer algebra.  The two genuinely new laws are named separately:

* `LaguerreArchimedeanHeightBridge` (A_infinity), and
* `FinitePlaceContentSurplus` (A_f).

Neither law is declared as an axiom or inhabited in this module.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.PrimitiveDirichletAdelicClosure

open PrimitiveDirichletLaguerreBounds
open CanonicalPrimeContentClosure
open UniformAdjacentSaturation
open LanglandsAssembly
open LanglandsAssembly.AHVRPNTSharpCutoff

/-- One finite archimedean stage.  The actual Dirichlet prime-Laguerre
coefficient controls an integer height, and that height strictly dominates
the budgeted canonical cross-numerator. -/
structure ArchimedeanHeightStage
    (M : PrimitiveDirichletLaguerreBounds.Model) (k B : ℕ) where
  character : PrimitiveCharacter
  laguerreIndex : ℕ
  J : ℕ
  n : ℕ
  height : ℕ
  cross_dominated :
    (B : ℤ) *
        crossNumerator (OddZetaEulerHankel.hankelRoot k) J n <
      (height : ℤ)
  height_control :
    (height : ℝ) ≤
      ((B + 1 : ℕ) : ℝ) *
        (1 + ‖finiteCoefficient M character laguerreIndex‖)

/-- OPEN A_infinity.  Characterwise subexponential Laguerre control must
produce an actual canonical section and a finite integer cross-height for
every odd weight and denominator budget. -/
def LaguerreArchimedeanHeightBridge
    (M : PrimitiveDirichletLaguerreBounds.Model) : Prop :=
  CharacterwiseFinitePrimeLaguerreBounds M →
    ∀ k : ℕ, 1 ≤ k → ∀ B : ℕ, 1 ≤ B →
      Nonempty (ArchimedeanHeightStage M k B)

/-- OPEN A_f.  Every stage produced by A_infinity must be covered by an
explicit product of local prime powers dividing the previous reduced
canonical denominator. -/
def FinitePlaceContentSurplus
    (M : PrimitiveDirichletLaguerreBounds.Model) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ B : ℕ, 1 ≤ B →
    ∀ S : ArchimedeanHeightStage M k B,
      Nonempty
        (PrimePowerFactorAt
          (OddZetaEulerHankel.hankelRoot k) S.J S.n S.height)

/-- The two adelic laws convert characterwise finite arithmetic bounds into
the exact all-weight global content surplus. -/
theorem uniformGlobalContentSurplus_of_adelic_bridges
    (M : PrimitiveDirichletLaguerreBounds.Model)
    (hBounds : CharacterwiseFinitePrimeLaguerreBounds M)
    (hInfinity : LaguerreArchimedeanHeightBridge M)
    (hFinite : FinitePlaceContentSurplus M) :
    UniformGlobalContentSurplus := by
  intro k hk B hB
  obtain ⟨S⟩ := hInfinity hBounds k hk B hB
  obtain ⟨P⟩ := hFinite k hk B hB S
  exact ⟨S.J, S.n,
    globalContentCheck_of_height_and_primePowerFactor
      (OddZetaEulerHankel.hankelRoot k) B S.J S.n S.height
      S.cross_dominated P⟩

/-- The exact closure from finite arithmetic bounds through A_infinity and A_f
to the frozen canonical conjecture. -/
theorem conjectureZetaOdd_of_characterwiseBounds_and_adelic_bridges
    (M : PrimitiveDirichletLaguerreBounds.Model)
    (hBounds : CharacterwiseFinitePrimeLaguerreBounds M)
    (hInfinity : LaguerreArchimedeanHeightBridge M)
    (hFinite : FinitePlaceContentSurplus M) :
    CONJECTURE_ZETA_ODD :=
  CONJECTURE_ZETA_ODD_IFF_UNIFORM_GLOBAL_CONTENT_SURPLUS.mpr
    (uniformGlobalContentSurplus_of_adelic_bridges
      M hBounds hInfinity hFinite)

/-- The requested generalized-RH target at the primitive Dirichlet level. -/
def ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS
    (M : PrimitiveDirichletLaguerreBounds.Model) : Prop :=
  PoissonLelong.PrimitiveDirichletGRH ∧
    LaguerreArchimedeanHeightBridge M ∧
      FinitePlaceContentSurplus M

/-- Expanded atlas form: primitive GRH supplies the characterwise finite
Laguerre node, while the two independently replaceable adelic laws remain. -/
theorem ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_IFF_CHAIN
    (M : PrimitiveDirichletLaguerreBounds.Model) :
    ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS M ↔
      PoissonLelong.PrimitiveDirichletGRH ∧
        CharacterwiseFinitePrimeLaguerreBounds M ∧
          LaguerreArchimedeanHeightBridge M ∧
            FinitePlaceContentSurplus M := by
  constructor
  · rintro ⟨hGRH, hInfinity, hFinite⟩
    exact ⟨hGRH,
      characterwiseFiniteBounds_of_primitiveDirichletGRH M hGRH,
      hInfinity, hFinite⟩
  · rintro ⟨hGRH, _hBounds, hInfinity, hFinite⟩
    exact ⟨hGRH, hInfinity, hFinite⟩

/-- Primitive Dirichlet adelic GRH-plus gives the fixed canonical admission. -/
theorem ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_TO_CONJECTURE_ZETA_ODD
    (M : PrimitiveDirichletLaguerreBounds.Model)
    (h : ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS M) :
    CONJECTURE_ZETA_ODD :=
  conjectureZetaOdd_of_characterwiseBounds_and_adelic_bridges M
    (characterwiseFiniteBounds_of_primitiveDirichletGRH M h.1)
    h.2.1 h.2.2

/-- Main actual-number conclusion. -/
theorem ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_TO_ALL_ODD_ZETA_IRRATIONAL
    (M : PrimitiveDirichletLaguerreBounds.Model)
    (h : ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS M) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL
    (ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_TO_CONJECTURE_ZETA_ODD M h)

/-- The selected external identity atlas can feed the target only through an
explicit identification with the literal primitive-character predicate. -/
theorem selectedPrimitiveNode_to_allOddZetaIrrational
    (M : PrimitiveDirichletLaguerreBounds.Model)
    (I : SelectedPrimitiveGRHIdentification)
    (hPrimitive :
      LanglandsAssembly.ATierableDirichletGRHIdentities.identities.closure.primitiveGRH)
    (hInfinity : LaguerreArchimedeanHeightBridge M)
    (hFinite : FinitePlaceContentSurplus M) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_TO_ALL_ODD_ZETA_IRRATIONAL M
    ⟨I.mp hPrimitive, hInfinity, hFinite⟩

/-- Global primitive-character PLSI conservation is another exact entry point. -/
theorem primitivePLSI_to_allOddZetaIrrational
    (M : PrimitiveDirichletLaguerreBounds.Model)
    (H : ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q),
      chi.IsPrimitive → PoissonLelong.DirichletHarness chi)
    (hconservation :
      ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
        (hp : chi.IsPrimitive),
        PoissonLelong.SpectralConservation (H q chi hp).data)
    (hInfinity : LaguerreArchimedeanHeightBridge M)
    (hFinite : FinitePlaceContentSurplus M) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) := by
  have hGRH : PoissonLelong.PrimitiveDirichletGRH :=
    (PoissonLelong.PLSI_SPECTRAL_CONSERVATION_IFF_PRIMITIVE_DIRICHLET_GRH H).mp
      hconservation
  exact ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_TO_ALL_ODD_ZETA_IRRATIONAL M
    ⟨hGRH, hInfinity, hFinite⟩

/-- Sharp AHVRPNT plus its actual five-field characterwise analytic package
enters through the project's existing GRH receiver; only A_infinity and A_f
remain as the new odd-zeta arithmetic obligations. -/
theorem sharpAHVRPNT_to_allOddZetaIrrational
    (M : PrimitiveDirichletLaguerreBounds.Model)
    (P : ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q),
      chi.IsPrimitive → CharacterSharpCutoffProviders chi)
    (hSharp : AHVRPNT_UNCONDITIONAL)
    (hInfinity : LaguerreArchimedeanHeightBridge M)
    (hFinite : FinitePlaceContentSurplus M) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_TO_ALL_ODD_ZETA_IRRATIONAL M
    ⟨AHVRPNT_SHARP_CUTOFF_TO_GRH P hSharp, hInfinity, hFinite⟩

end AttackOnZeta.PrimitiveDirichletAdelicClosure
