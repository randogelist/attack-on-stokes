import OddZetaConditional.PrimitiveDirichletLaguerreBounds
import OddZetaConditional.CanonicalHeightSandwichClosure
import OddZetaConditional.OddZetaUniformStructuralClosure

/-!
# Primitive Dirichlet GRH to canonical odd-zeta admission through finite height

This module separates the selected research chain into exact interfaces:

  PrimitiveDirichletGRH
    -> characterwise finite prime-Laguerre bounds
    -> archimedean canonical cross-heights
    -> denominator height surplus
    -> CONJECTURE_ZETA_ODD
    -> irrationality of every actual odd zeta value.

The older prime-power packet formulation is retained as a stronger certificate
format.  Its only load-bearing consequence is the direct denominator bound on
the same finite height.

No GRH inhabitant, bridge inhabitant, odd-zeta conjecture, or irrationality
statement is declared as an axiom in this module.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.PrimitiveDirichletAdelicClosure

open PrimitiveDirichletLaguerreBounds
open CanonicalPrimeContentClosure
open CanonicalHeightSandwichClosure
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

/-- Direct finite-place frontier.  The archimedean height selected above must
fit below the previous reduced canonical denominator. -/
def DenominatorHeightSurplus
    (M : PrimitiveDirichletLaguerreBounds.Model) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ B : ℕ, 1 ≤ B →
    ∀ S : ArchimedeanHeightStage M k B,
      S.height ≤ (OddZetaEulerHankel.hankelRoot k S.J S.n).den

/-- Stronger local certificate format: every selected height is covered by an
explicit product of prime powers dividing the previous reduced denominator. -/
def FinitePlaceContentSurplus
    (M : PrimitiveDirichletLaguerreBounds.Model) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ B : ℕ, 1 ≤ B →
    ∀ S : ArchimedeanHeightStage M k B,
      Nonempty
        (PrimePowerFactorAt
          (OddZetaEulerHankel.hankelRoot k) S.J S.n S.height)

/-- Prime-power packet coverage implies the direct denominator inequality. -/
theorem denominatorHeightSurplus_of_finitePlaceContentSurplus
    (M : PrimitiveDirichletLaguerreBounds.Model)
    (hFinite : FinitePlaceContentSurplus M) :
    DenominatorHeightSurplus M := by
  intro k hk B hB S
  obtain ⟨P⟩ := hFinite k hk B hB S
  have hproduct :
      primePowerProduct P.support P.exponent ≤
        (OddZetaEulerHankel.hankelRoot k S.J S.n).den :=
    Nat.le_of_dvd
      (OddZetaEulerHankel.hankelRoot k S.J S.n).den_pos
      P.product_dvd_previous_den
  exact P.height_le_product.trans hproduct

/-- The direct two-sided height conditions produce the exact uniform height
sandwich. -/
theorem uniformHeightSandwich_of_height_bridges
    (M : PrimitiveDirichletLaguerreBounds.Model)
    (hBounds : CharacterwiseFinitePrimeLaguerreBounds M)
    (hInfinity : LaguerreArchimedeanHeightBridge M)
    (hDenominator : DenominatorHeightSurplus M) :
    UniformHeightSandwich := by
  intro k hk B hB
  obtain ⟨S⟩ := hInfinity hBounds k hk B hB
  exact ⟨S.J, S.n,
    ⟨S.height, S.cross_dominated,
      hDenominator k hk B hB S⟩⟩

/-- Direct A-tier composition from characterwise bounds and the two finite
height inequalities to the frozen conjecture. -/
theorem conjectureZetaOdd_of_characterwiseBounds_and_height_bridges
    (M : PrimitiveDirichletLaguerreBounds.Model)
    (hBounds : CharacterwiseFinitePrimeLaguerreBounds M)
    (hInfinity : LaguerreArchimedeanHeightBridge M)
    (hDenominator : DenominatorHeightSurplus M) :
    CONJECTURE_ZETA_ODD :=
  CONJECTURE_ZETA_ODD_IFF_UNIFORM_HEIGHT_SANDWICH.mpr
    (uniformHeightSandwich_of_height_bridges
      M hBounds hInfinity hDenominator)

/-- The older prime-packet route remains an exact sufficient composition. -/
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

/-- The exact closure from finite arithmetic bounds through A_infinity and the
prime-packet form of A_f to the frozen canonical conjecture. -/
theorem conjectureZetaOdd_of_characterwiseBounds_and_adelic_bridges
    (M : PrimitiveDirichletLaguerreBounds.Model)
    (hBounds : CharacterwiseFinitePrimeLaguerreBounds M)
    (hInfinity : LaguerreArchimedeanHeightBridge M)
    (hFinite : FinitePlaceContentSurplus M) :
    CONJECTURE_ZETA_ODD :=
  CONJECTURE_ZETA_ODD_IFF_UNIFORM_GLOBAL_CONTENT_SURPLUS.mpr
    (uniformGlobalContentSurplus_of_adelic_bridges
      M hBounds hInfinity hFinite)

/-- Reduced generalized-RH target.  The two genuinely new mathematical inputs
are now the Laguerre-to-cross-height producer and the direct denominator upper
bound. -/
def ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS
    (M : PrimitiveDirichletLaguerreBounds.Model) : Prop :=
  PoissonLelong.PrimitiveDirichletGRH ∧
    LaguerreArchimedeanHeightBridge M ∧
      DenominatorHeightSurplus M

/-- Expanded atlas for the reduced target. -/
theorem ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_IFF_CHAIN
    (M : PrimitiveDirichletLaguerreBounds.Model) :
    ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS M ↔
      PoissonLelong.PrimitiveDirichletGRH ∧
        CharacterwiseFinitePrimeLaguerreBounds M ∧
          LaguerreArchimedeanHeightBridge M ∧
            DenominatorHeightSurplus M := by
  constructor
  · rintro ⟨hGRH, hInfinity, hDenominator⟩
    exact ⟨hGRH,
      characterwiseFiniteBounds_of_primitiveDirichletGRH M hGRH,
      hInfinity, hDenominator⟩
  · rintro ⟨hGRH, _hBounds, hInfinity, hDenominator⟩
    exact ⟨hGRH, hInfinity, hDenominator⟩

/-- Reduced Dirichlet height-GRH-plus gives the fixed canonical admission. -/
theorem ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_TO_CONJECTURE_ZETA_ODD
    (M : PrimitiveDirichletLaguerreBounds.Model)
    (h : ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS M) :
    CONJECTURE_ZETA_ODD :=
  conjectureZetaOdd_of_characterwiseBounds_and_height_bridges M
    (characterwiseFiniteBounds_of_primitiveDirichletGRH M h.1)
    h.2.1 h.2.2

/-- Reduced target gives irrationality of every actual odd zeta value. -/
theorem ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_TO_ALL_ODD_ZETA_IRRATIONAL
    (M : PrimitiveDirichletLaguerreBounds.Model)
    (h : ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS M) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL
    (ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_TO_CONJECTURE_ZETA_ODD M h)

/-- The original prime-packet generalized-RH target. -/
def ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS
    (M : PrimitiveDirichletLaguerreBounds.Model) : Prop :=
  PoissonLelong.PrimitiveDirichletGRH ∧
    LaguerreArchimedeanHeightBridge M ∧
      FinitePlaceContentSurplus M

/-- The stronger packet target maps into the reduced height target. -/
theorem ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_TO_HEIGHT_GRH_PLUS
    (M : PrimitiveDirichletLaguerreBounds.Model)
    (h : ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS M) :
    ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS M :=
  ⟨h.1, h.2.1,
    denominatorHeightSurplus_of_finitePlaceContentSurplus M h.2.2⟩

/-- Expanded atlas form for the original target. -/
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
  ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_TO_CONJECTURE_ZETA_ODD M
    (ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_TO_HEIGHT_GRH_PLUS M h)

/-- Main actual-number conclusion. -/
theorem ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_TO_ALL_ODD_ZETA_IRRATIONAL
    (M : PrimitiveDirichletLaguerreBounds.Model)
    (h : ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS M) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_TO_ALL_ODD_ZETA_IRRATIONAL M
    (ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_TO_HEIGHT_GRH_PLUS M h)

/-- Exact remaining frontier after all proved equivalences are compressed. -/
def PRIMITIVE_DIRICHLET_GRH_TO_ODD_ZETA_HEIGHT_SANDWICH : Prop :=
  PoissonLelong.PrimitiveDirichletGRH → UniformHeightSandwich

/-- The named height frontier is exactly the missing implication from literal
primitive Dirichlet GRH to the frozen canonical conjecture. -/
theorem PRIMITIVE_DIRICHLET_GRH_TO_ODD_ZETA_HEIGHT_SANDWICH_IFF :
    PRIMITIVE_DIRICHLET_GRH_TO_ODD_ZETA_HEIGHT_SANDWICH ↔
      (PoissonLelong.PrimitiveDirichletGRH → CONJECTURE_ZETA_ODD) := by
  constructor
  · intro h hGRH
    exact CONJECTURE_ZETA_ODD_IFF_UNIFORM_HEIGHT_SANDWICH.mpr (h hGRH)
  · intro h hGRH
    exact CONJECTURE_ZETA_ODD_IFF_UNIFORM_HEIGHT_SANDWICH.mp (h hGRH)

/-- Closing the named height frontier closes the actual all-odd irrationality
conclusion under literal primitive Dirichlet GRH. -/
theorem allOddZetaIrrational_of_primitiveGRH_and_heightFrontier
    (hFrontier : PRIMITIVE_DIRICHLET_GRH_TO_ODD_ZETA_HEIGHT_SANDWICH)
    (hGRH : PoissonLelong.PrimitiveDirichletGRH) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  ALL_ODD_ZETA_IRRATIONAL_OF_UNIFORM_HEIGHT_SANDWICH
    (hFrontier hGRH)

/-- The selected external identity atlas can feed the reduced target only
through an explicit identification with the literal primitive predicate. -/
theorem selectedPrimitiveNode_to_allOddZetaIrrational
    (M : PrimitiveDirichletLaguerreBounds.Model)
    (I : SelectedPrimitiveGRHIdentification)
    (hPrimitive :
      LanglandsAssembly.ATierableDirichletGRHIdentities.identities.closure.primitiveGRH)
    (hInfinity : LaguerreArchimedeanHeightBridge M)
    (hDenominator : DenominatorHeightSurplus M) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_TO_ALL_ODD_ZETA_IRRATIONAL M
    ⟨I.mp hPrimitive, hInfinity, hDenominator⟩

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
    (hDenominator : DenominatorHeightSurplus M) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) := by
  have hGRH : PoissonLelong.PrimitiveDirichletGRH :=
    (PoissonLelong.PLSI_SPECTRAL_CONSERVATION_IFF_PRIMITIVE_DIRICHLET_GRH H).mp
      hconservation
  exact ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_TO_ALL_ODD_ZETA_IRRATIONAL M
    ⟨hGRH, hInfinity, hDenominator⟩

/-- Sharp AHVRPNT plus its actual five-field characterwise analytic package
enters through the project's existing GRH receiver; only A_infinity and the
direct denominator-height surplus remain as odd-zeta arithmetic obligations. -/
theorem sharpAHVRPNT_to_allOddZetaIrrational
    (M : PrimitiveDirichletLaguerreBounds.Model)
    (P : ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q),
      chi.IsPrimitive → CharacterSharpCutoffProviders chi)
    (hSharp : AHVRPNT_UNCONDITIONAL)
    (hInfinity : LaguerreArchimedeanHeightBridge M)
    (hDenominator : DenominatorHeightSurplus M) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_TO_ALL_ODD_ZETA_IRRATIONAL M
    ⟨AHVRPNT_SHARP_CUTOFF_TO_GRH P hSharp,
      hInfinity, hDenominator⟩

end AttackOnZeta.PrimitiveDirichletAdelicClosure
