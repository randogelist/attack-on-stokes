import LanglandsAssembly.PoissonLelongCore
import LanglandsAssembly.GrandRHArithmeticSkeleton
import LanglandsAssembly.AHVRPNTHVRDirichletLaguerreBridge
import LanglandsAssembly.AHVRPNTSharpCutoffClosure
import LanglandsAssembly.ATierableDirichletGRHIdentities

/-!
# Literal primitive-Dirichlet GRH to characterwise finite prime-Laguerre bounds

The model below is an exact arithmetic realization, not a target theorem.  It
assigns every primitive character a datum in one `AutomorphicData`, assigns
every datum a primitive character whose zeros read the datum's nontrivial
zeros, and identifies the datum's von Mangoldt coefficients with the literal
Dirichlet sharp coefficients.

Under the existing `GRAND_RH_iff_finiteArithmeticBound` theorem, literal
`PoissonLelong.PrimitiveDirichletGRH` then gives subexponential control of the
actual finite prime-Laguerre sequence for every primitive character.  The
exact Dirichlet-window formula is supplied by the existing
`AHVRPNTHVRDirichletLaguerreBridge` theorem.

No GRH inhabitant, content estimate, odd-zeta conjecture, or irrationality
statement is assumed or declared here.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.PrimitiveDirichletLaguerreBounds

open LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton
open LanglandsAssembly.AHVRPNTHVRDirichletLaguerreBridge
open LanglandsAssembly.AHVRPNTSharpCutoff

/-- A primitive complex Dirichlet character with its nonzero modulus carried
as data, so it can index one uniform arithmetic model. -/
structure PrimitiveCharacter where
  modulus : ℕ
  modulus_ne : modulus ≠ 0
  character : DirichletCharacter ℂ modulus
  primitive : character.IsPrimitive

namespace PrimitiveCharacter

instance (P : PrimitiveCharacter) : NeZero P.modulus := ⟨P.modulus_ne⟩

end PrimitiveCharacter

/-- One arithmetic model covering every primitive character and no additional
uncontrolled zero type.  `characterOf` is used for zero exclusion;
`datumOf` and `specialization` are used for the finite arithmetic readout. -/
structure Model where
  arithmetic : AutomorphicData
  datumOf : PrimitiveCharacter → arithmetic.Datum
  characterOf : arithmetic.Datum → PrimitiveCharacter
  zero_readout :
    ∀ (D : arithmetic.Datum) (rho : ℂ),
      NontrivialZero arithmetic D rho →
        DirichletCharacter.LFunction (characterOf D).character rho = 0
  specialization :
    ∀ P : PrimitiveCharacter,
      DirichletLaguerreSpecialization arithmetic (datumOf P) P.character
  equivalence : EquivalenceConditions arithmetic

/-- The literal characterwise finite coefficient, with the project-normalized
Euler point, Laguerre weight, factor five, and exponential cutoff. -/
def finiteCoefficient (M : Model) (P : PrimitiveCharacter) (m : ℕ) : ℂ :=
  poleTaylorCoefficient M.arithmetic (M.datumOf P) m -
    5 * dirichletLaguerreWindow P.character m (primeCutoff m)

/-- Characterwise subexponential control of those literal finite coefficients. -/
def CharacterwiseFinitePrimeLaguerreBounds (M : Model) : Prop :=
  ∀ P : PrimitiveCharacter, Subexponential (finiteCoefficient M P)

/-- The characterwise coefficient is definitionally attached to the project's
actual automorphic finite prime-Laguerre statistic. -/
theorem finiteCoefficient_eq_finitePrimeLaguerre
    (M : Model) (P : PrimitiveCharacter) (m : ℕ) :
    finiteCoefficient M P m =
      finitePrimeLaguerre M.arithmetic (M.datumOf P) m := by
  symm
  exact finitePrimeLaguerre_eq_dirichletWindow
    M.arithmetic (M.datumOf P) P.character (M.specialization P) m

/-- Literal primitive Dirichlet GRH excludes every right-of-line zero in the
uniform arithmetic model. -/
theorem grandRH_of_primitiveDirichletGRH
    (M : Model) (h : PoissonLelong.PrimitiveDirichletGRH) :
    GRAND_RH M.arithmetic := by
  intro D rho hzero
  let P : PrimitiveCharacter := M.characterOf D
  have hz : DirichletCharacter.LFunction P.character rho = 0 := by
    simpa only [P] using M.zero_readout D rho hzero
  exact h P.modulus P.character P.primitive rho
    hzero.1 hzero.2.1 hz

/-- First edge of the closure chain.  The proof uses the existing
Grand-RH/finite-arithmetic equivalence and the exact Dirichlet-window identity. -/
theorem characterwiseFiniteBounds_of_primitiveDirichletGRH
    (M : Model) (h : PoissonLelong.PrimitiveDirichletGRH) :
    CharacterwiseFinitePrimeLaguerreBounds M := by
  have hGrand : GRAND_RH M.arithmetic :=
    grandRH_of_primitiveDirichletGRH M h
  have hFinite : FiniteArithmeticBound M.arithmetic :=
    (GRAND_RH_iff_finiteArithmeticBound M.arithmetic M.equivalence).1 hGrand
  intro P
  have heq : finiteCoefficient M P =
      finitePrimeLaguerre M.arithmetic (M.datumOf P) := by
    funext m
    exact finiteCoefficient_eq_finitePrimeLaguerre M P m
  rw [heq]
  exact hFinite (M.datumOf P)

/-- Exact identification needed to reuse the selected external identity atlas
without pretending its abstract primitive node is definitionally the literal
Poisson-Lelong predicate. -/
def SelectedPrimitiveGRHIdentification : Prop :=
  LanglandsAssembly.ATierableDirichletGRHIdentities.identities.closure.primitiveGRH ↔
    PoissonLelong.PrimitiveDirichletGRH

theorem characterwiseFiniteBounds_of_selectedPrimitiveNode
    (M : Model) (I : SelectedPrimitiveGRHIdentification)
    (h : LanglandsAssembly.ATierableDirichletGRHIdentities.identities.closure.primitiveGRH) :
    CharacterwiseFinitePrimeLaguerreBounds M :=
  characterwiseFiniteBounds_of_primitiveDirichletGRH M (I.mp h)

/-- PLSI conservation for exact primitive harnesses reaches the same finite
arithmetic node, with every analytic and zero-readout provider retained. -/
theorem characterwiseFiniteBounds_of_primitivePLSI
    (M : Model)
    (H : ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q),
      chi.IsPrimitive → PoissonLelong.DirichletHarness chi)
    (hconservation :
      ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
        (hp : chi.IsPrimitive),
        PoissonLelong.SpectralConservation (H q chi hp).data) :
    CharacterwiseFinitePrimeLaguerreBounds M :=
  characterwiseFiniteBounds_of_primitiveDirichletGRH M
    ((PoissonLelong.PLSI_SPECTRAL_CONSERVATION_IFF_PRIMITIVE_DIRICHLET_GRH H).mp
      hconservation)

/-- The existing sharp-AHVRPNT receiver can also supply the literal GRH node;
its reconstruction input and all five characterwise analytic providers remain
explicit arguments. -/
theorem characterwiseFiniteBounds_of_sharpAHVRPNT
    (M : Model)
    (P : ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q),
      chi.IsPrimitive → CharacterSharpCutoffProviders chi)
    (hSharp : AHVRPNT_UNCONDITIONAL) :
    CharacterwiseFinitePrimeLaguerreBounds M :=
  characterwiseFiniteBounds_of_primitiveDirichletGRH M
    (AHVRPNT_SHARP_CUTOFF_TO_GRH P hSharp)

end AttackOnZeta.PrimitiveDirichletLaguerreBounds
