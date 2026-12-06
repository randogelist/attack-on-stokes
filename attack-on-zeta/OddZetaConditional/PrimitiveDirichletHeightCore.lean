import OddZetaConditional.PrimitiveDirichletLaguerreBoundsCore
import OddZetaConditional.CanonicalHeightSandwichClosure

/-!
# Minimal primitive-Dirichlet height frontier

This module isolates the load-bearing chain from literal primitive Dirichlet
GRH to the canonical odd-zeta height sandwich. It imports neither the selected
abstract GRH atlas nor the standing sharp-AHVRPNT axiom.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.PrimitiveDirichletHeightCore

open LanglandsAssembly
open PrimitiveDirichletLaguerreBounds
open CanonicalHeightSandwichClosure
open UniformAdjacentSaturation

/-- One finite archimedean stage selected from a literal characterwise
prime-Laguerre coefficient. -/
structure ArchimedeanHeightStage
    (M : Model) (k B : ℕ) where
  character : PrimitiveCharacter
  laguerreIndex : ℕ
  J : ℕ
  n : ℕ
  height : ℕ
  cross_dominated :
    (B : ℤ) * crossNumerator (OddZetaEulerHankel.hankelRoot k) J n <
      (height : ℤ)
  height_control :
    (height : ℝ) ≤
      ((B + 1 : ℕ) : ℝ) *
        (1 + ‖finiteCoefficient M character laguerreIndex‖)

/-- Open archimedean readout: characterwise finite control must select an
actual canonical cross-height at every odd weight and positive budget. -/
def LaguerreArchimedeanHeightBridge (M : Model) : Prop :=
  CharacterwiseFinitePrimeLaguerreBounds M →
    ∀ k : ℕ, 1 ≤ k → ∀ B : ℕ, 1 ≤ B →
      Nonempty (ArchimedeanHeightStage M k B)

/-- Open finite-place readout: every selected height lies below the previous
reduced canonical denominator. -/
def DenominatorHeightSurplus (M : Model) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ B : ℕ, 1 ≤ B →
    ∀ S : ArchimedeanHeightStage M k B,
      S.height ≤ (OddZetaEulerHankel.hankelRoot k S.J S.n).den

/-- The two explicit inequalities produce the exact uniform height sandwich. -/
theorem uniformHeightSandwich_of_height_bridges
    (M : Model)
    (hBounds : CharacterwiseFinitePrimeLaguerreBounds M)
    (hInfinity : LaguerreArchimedeanHeightBridge M)
    (hDenominator : DenominatorHeightSurplus M) :
    UniformHeightSandwich := by
  intro k hk B hB
  obtain ⟨S⟩ := hInfinity hBounds k hk B hB
  exact ⟨S.J, S.n,
    ⟨S.height, S.cross_dominated,
      hDenominator k hk B hB S⟩⟩

/-- Characterwise bounds plus the two finite readouts give the frozen
canonical conjecture. -/
theorem conjectureZetaOdd_of_characterwiseBounds_and_height_bridges
    (M : Model)
    (hBounds : CharacterwiseFinitePrimeLaguerreBounds M)
    (hInfinity : LaguerreArchimedeanHeightBridge M)
    (hDenominator : DenominatorHeightSurplus M) :
    CONJECTURE_ZETA_ODD :=
  CONJECTURE_ZETA_ODD_IFF_UNIFORM_HEIGHT_SANDWICH.mpr
    (uniformHeightSandwich_of_height_bridges
      M hBounds hInfinity hDenominator)

/-- Minimal generalized-RH-plus target. -/
def ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS (M : Model) : Prop :=
  PoissonLelong.PrimitiveDirichletGRH ∧
    LaguerreArchimedeanHeightBridge M ∧
      DenominatorHeightSurplus M

/-- Expanded form showing the finite arithmetic node supplied by GRH. -/
theorem ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_IFF_CHAIN
    (M : Model) :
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

/-- Minimal height-GRH-plus closes the canonical conjecture. -/
theorem ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_TO_CONJECTURE_ZETA_ODD
    (M : Model)
    (h : ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS M) :
    CONJECTURE_ZETA_ODD :=
  conjectureZetaOdd_of_characterwiseBounds_and_height_bridges M
    (characterwiseFiniteBounds_of_primitiveDirichletGRH M h.1)
    h.2.1 h.2.2

/-- Minimal height-GRH-plus gives irrationality of every actual odd zeta
value through the constructed uniform receiver. -/
theorem ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_TO_ALL_ODD_ZETA_IRRATIONAL
    (M : Model)
    (h : ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS M) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL
    (ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_TO_CONJECTURE_ZETA_ODD M h)

/-- The single remaining literal-GRH frontier after all exact reductions. -/
def PRIMITIVE_DIRICHLET_GRH_TO_ODD_ZETA_HEIGHT_SANDWICH : Prop :=
  PoissonLelong.PrimitiveDirichletGRH → UniformHeightSandwich

/-- Exact identification of the named frontier with GRH-to-conjecture. -/
theorem PRIMITIVE_DIRICHLET_GRH_TO_ODD_ZETA_HEIGHT_SANDWICH_IFF :
    PRIMITIVE_DIRICHLET_GRH_TO_ODD_ZETA_HEIGHT_SANDWICH ↔
      (PoissonLelong.PrimitiveDirichletGRH → CONJECTURE_ZETA_ODD) := by
  constructor
  · intro h hGRH
    exact CONJECTURE_ZETA_ODD_IFF_UNIFORM_HEIGHT_SANDWICH.mpr (h hGRH)
  · intro h hGRH
    exact CONJECTURE_ZETA_ODD_IFF_UNIFORM_HEIGHT_SANDWICH.mp (h hGRH)

/-- Closing the named frontier closes all odd-zeta irrationality under literal
primitive Dirichlet GRH. -/
theorem allOddZetaIrrational_of_primitiveGRH_and_heightFrontier
    (hFrontier : PRIMITIVE_DIRICHLET_GRH_TO_ODD_ZETA_HEIGHT_SANDWICH)
    (hGRH : PoissonLelong.PrimitiveDirichletGRH) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  ALL_ODD_ZETA_IRRATIONAL_OF_UNIFORM_HEIGHT_SANDWICH
    (hFrontier hGRH)

end AttackOnZeta.PrimitiveDirichletHeightCore
