import LanglandsAssembly.PoissonLelongCore
import LanglandsAssembly.GrandRHArithmeticSkeleton
import LanglandsAssembly.DirichletLaguerreFiniteIdentity

/-!
# Core primitive-Dirichlet GRH to finite prime-Laguerre bounds

This module contains the literal primitive-character model and the direct
GRH/PLSI receiving theorems.  It has no dependency on the selected abstract
Dirichlet atlas or on the standing sharp-AHVRPNT axiom.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.PrimitiveDirichletLaguerreBounds

open LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton
open LanglandsAssembly.AHVRPNTHVRDirichletLaguerreBridge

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
uncontrolled zero type. -/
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

/-- The literal characterwise finite coefficient at the project-normalized
Euler point, Laguerre weight, factor five, and exponential cutoff. -/
def finiteCoefficient (M : Model) (P : PrimitiveCharacter) (m : ℕ) : ℂ :=
  poleTaylorCoefficient M.arithmetic (M.datumOf P) m -
    5 * dirichletLaguerreWindow P.character m (primeCutoff m)

/-- Characterwise subexponential control of the literal finite coefficients. -/
def CharacterwiseFinitePrimeLaguerreBounds (M : Model) : Prop :=
  ∀ P : PrimitiveCharacter, Subexponential (finiteCoefficient M P)

/-- The characterwise coefficient is exactly the automorphic finite
prime-Laguerre statistic. -/
theorem finiteCoefficient_eq_finitePrimeLaguerre
    (M : Model) (P : PrimitiveCharacter) (m : ℕ) :
    finiteCoefficient M P m =
      finitePrimeLaguerre M.arithmetic (M.datumOf P) m := by
  symm
  exact finitePrimeLaguerre_eq_dirichletWindow
    M.arithmetic (M.datumOf P) P.character (M.specialization P) m

/-- Literal primitive Dirichlet GRH excludes every off-line zero in the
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

/-- Literal primitive Dirichlet GRH gives characterwise finite arithmetic
bounds through the explicit project equivalence package. -/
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

/-- PLSI conservation for exact primitive harnesses reaches the same finite
arithmetic node. -/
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

end AttackOnZeta.PrimitiveDirichletLaguerreBounds
