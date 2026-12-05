import LanglandsAssembly.AHVRPNTSharpCutoffClosure
import LanglandsAssembly.ATierableAxiomEndpoints

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology CompactlySupported

namespace LanglandsAssembly
namespace AHVRPNTATierToSharp

open AHVRPNTSharpCutoff

/--
A character-wise refinement of the registered principal AHVRPNT contract.

This is deliberately only an adapter interface.  It does not assert an
inhabitant.  The two identification fields say that the abstract registered
prime/zero statistics are exactly the literal moving-abscissa sharp-cutoff
statistics for the specified primitive character.
-/
structure CharacterwiseSharpAHVRPNTEndpoint where
  endpoint :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → PrincipalAHVRPNT

  prime_identification :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (hχ : χ.IsPrimitive) (X : ℕ) (f : TestFunction),
      (endpoint q χ hχ).primeStatistic X f =
        AHVRPNTSharpCutoff.primeStatistic χ X f

  zero_identification :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (hχ : χ.IsPrimitive) (f : TestFunction),
      (endpoint q χ hχ).zeroStatistic f =
        AHVRPNTSharpCutoff.zeroStatistic χ f

/--
Once the registered AHVRPNT object is available character-wise and its two
statistics are identified with the literal sharp-cutoff formulas, the sharp
reconstruction statement follows formally from the registered reconstruction
field.
-/
theorem AHVRPNT_SHARP_OF_CHARACTERWISE_A_TIER_ENDPOINT
    (E : CharacterwiseSharpAHVRPNTEndpoint) :
    AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL := by
  intro q _ χ hχ f
  have h := (E.endpoint q χ hχ).reconstruction f
  simpa only [
    E.prime_identification q χ hχ,
    E.zero_identification q χ hχ
  ] using h

/--
A weaker packaging useful when the family reconstruction theorem is supplied
directly, for example by the historical
`zeroCountingMeasure_from_primePowers` theorem after importing its
character-wise AHVR premise.
-/
structure CharacterwiseSharpReconstructionProvider where
  reconstruction :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → SharpReconstruction χ

theorem AHVRPNT_SHARP_OF_CHARACTERWISE_RECONSTRUCTION
    (E : CharacterwiseSharpReconstructionProvider) :
    AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL := by
  intro q _ χ hχ
  exact E.reconstruction q χ hχ

/--
The current project registry exposes only one abstract principal AHVRPNT
object.  This projection records that object without pretending it carries
Dirichlet-character indexing or literal statistic identification.
-/
def registeredPrincipalAHVRPNT : PrincipalAHVRPNT :=
  ATierableAxiomEndpoints.A_TIERABLE_PRINCIPAL_AHVRPNT_ENDPOINT

/--
Exact boundary of the current registered endpoint: supplying a
character-wise realization of the principal contract plus the literal
statistic identifications is sufficient for the sharp endpoint.
-/
def SharpLiftConditions : Prop :=
  Nonempty CharacterwiseSharpAHVRPNTEndpoint

theorem AHVRPNT_SHARP_OF_A_TIER_LIFT_CONDITIONS
    (h : SharpLiftConditions) :
    AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL := by
  rcases h with ⟨E⟩
  exact AHVRPNT_SHARP_OF_CHARACTERWISE_A_TIER_ENDPOINT E

#print axioms AHVRPNT_SHARP_OF_CHARACTERWISE_A_TIER_ENDPOINT
#print axioms AHVRPNT_SHARP_OF_CHARACTERWISE_RECONSTRUCTION
#print axioms AHVRPNT_SHARP_OF_A_TIER_LIFT_CONDITIONS

end AHVRPNTATierToSharp
end LanglandsAssembly
