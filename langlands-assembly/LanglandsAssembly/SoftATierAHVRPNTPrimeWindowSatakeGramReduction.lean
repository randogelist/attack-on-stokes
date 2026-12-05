import LanglandsAssembly.AHVRPNTSharpCutoffMaster
import LanglandsAssembly.SoftATierExactPLSIPositiveSatakeGramReduction

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierAHVRPNTPrimeWindowSatakeGramReduction

open ATierGrandRHStructural
open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open PLSIAxiomatic
open SoftATierExactPLSIBalancedMomentAmplification
open SoftATierExactPLSISatakeGramEnergy
open SoftATierExactPLSIPositiveSatakeGramReduction
open AHVRPNTSharpCutoff

/-!
# Prime-window positive Satake Gram reduction

The one-place positive reduction

  0 <= delta(Re rho) <= c(D,rho) * E(S_v)

is stronger than the form naturally produced by a sharp prime cutoff. A prime
window instead yields a finite positive sum of local Gram energies plus a
nonnegative remainder which can be made arbitrarily small:

  0 <= delta(Re rho)
  delta(Re rho) <= r_X(D,rho)
    + sum_{v in V_X(D,rho)} w_X(D,rho,v) E(S_v),

with `w_X >= 0` and `r_X -> 0` in the epsilon sense.

Under Ramanujan every local Gram energy is zero. Choosing a window with
remainder smaller than half a hypothetical positive Cayley defect squeezes the
defect to zero. Thus this asymptotic prime-window interface is sufficient for
`RAMANUJAN_GL -> GRAND_RH_PLUS` and is a better match for the literal AHVRPNT
sharp-cutoff architecture than a single selected place.

No selected inhabitant of either reduction is asserted in this module.
-/

/-- Epsilon-form positive reduction. This is the limit-free normal form of a
prime-window decomposition with vanishing remainder. -/
structure AsymptoticPositiveCayleySatakeGramReduction
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [DecidableEq V] (S : V → SatakeDatum) : Prop where
  defect_nonneg :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ → 0 ≤ A.cayleyDefect ρ.re
  approximate :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ →
      ∀ ε : ℝ, 0 < ε →
        ∃ support : Finset V, ∃ weight : V → ℝ,
          (∀ v ∈ support, 0 ≤ weight v) ∧
          A.cayleyDefect ρ.re ≤ ε +
            ∑ v ∈ support,
              weight v * satakeBalancedEnergy (S v)

/-- Explicit prime-window form of the same asymptotic reduction. -/
structure PrimeWindowPositiveCayleySatakeGramReduction
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [DecidableEq V] (S : V → SatakeDatum) : Prop where
  support : F.Datum → ℂ → ℕ → Finset V
  weight : F.Datum → ℂ → ℕ → V → ℝ
  remainder : F.Datum → ℂ → ℕ → ℝ
  defect_nonneg :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ → 0 ≤ A.cayleyDefect ρ.re
  weight_nonneg :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ →
      ∀ X : ℕ, ∀ v ∈ support D ρ X,
        0 ≤ weight D ρ X v
  remainder_nonneg :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ →
      ∀ X : ℕ, 0 ≤ remainder D ρ X
  remainder_vanishes :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ →
      ∀ ε : ℝ, 0 < ε →
        ∃ X : ℕ, remainder D ρ X ≤ ε
  dominate :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ →
      ∀ X : ℕ,
        A.cayleyDefect ρ.re ≤ remainder D ρ X +
          ∑ v ∈ support D ρ X,
            weight D ρ X v * satakeBalancedEnergy (S v)

/-- A prime-window reduction canonically yields the epsilon-form reduction. -/
def asymptoticReductionOfPrimeWindow
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [DecidableEq V] (S : V → SatakeDatum)
    (P : PrimeWindowPositiveCayleySatakeGramReduction A F S) :
    AsymptoticPositiveCayleySatakeGramReduction A F S where
  defect_nonneg := P.defect_nonneg
  approximate := by
    intro D ρ hρ ε hε
    obtain ⟨X, hX⟩ := P.remainder_vanishes D ρ hρ ε hε
    refine ⟨P.support D ρ X, P.weight D ρ X,
      P.weight_nonneg D ρ hρ X, ?_⟩
    exact (P.dominate D ρ hρ X).trans (add_le_add_right hX _)

/-- A one-place positive reduction is the singleton special case of a
prime-window reduction, with identically zero remainder. -/
def primeWindowReductionOfPositiveReduction
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [DecidableEq V] (S : V → SatakeDatum)
    (R : PositiveCayleySatakeGramReduction A F S) :
    PrimeWindowPositiveCayleySatakeGramReduction A F S where
  support := fun D ρ _X => {R.localIndex D ρ}
  weight := fun D ρ _X _v => R.scale D ρ
  remainder := fun _D _ρ _X => 0
  defect_nonneg := fun D ρ hρ => (R.dominate D ρ hρ).1
  weight_nonneg := by
    intro D ρ hρ X v hv
    exact R.scale_nonneg D ρ hρ
  remainder_nonneg := by
    intro D ρ hρ X
    exact le_rfl
  remainder_vanishes := by
    intro D ρ hρ ε hε
    exact ⟨0, hε.le⟩
  dominate := by
    intro D ρ hρ X
    simpa using (R.dominate D ρ hρ).2

/-- Ramanujan annihilates every local Gram-energy term; the arbitrarily small
remainder then forces every family Cayley defect to vanish. -/
theorem RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_ASYMPTOTIC_SATAKE_GRAM_REDUCTION
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [DecidableEq V] (S : V → SatakeDatum)
    (R : AsymptoticPositiveCayleySatakeGramReduction A F S)
    (hRamanujan : RAMANUJAN_GL S) :
    GRAND_RH_PLUS F := by
  intro D ρ hρ
  apply (A.cayleyDefect_eq_zero_iff ρ.re).1
  by_contra hne
  have hpos : 0 < A.cayleyDefect ρ.re :=
    lt_of_le_of_ne (R.defect_nonneg D ρ hρ) (Ne.symm hne)
  obtain ⟨support, weight, hweight, hdom⟩ :=
    R.approximate D ρ hρ (A.cayleyDefect ρ.re / 2) (by linarith)
  have hsum :
      (∑ v ∈ support,
        weight v * satakeBalancedEnergy (S v)) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    rw [(SATAKE_BALANCED_ENERGY_EQ_ZERO_IFF_RAMANUJAN (S v)).2
      (hRamanujan v), mul_zero]
  rw [hsum, add_zero] at hdom
  linarith

/-- Prime-window version of the reverse implication. -/
theorem RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_PRIME_WINDOW_SATAKE_GRAM_REDUCTION
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [DecidableEq V] (S : V → SatakeDatum)
    (P : PrimeWindowPositiveCayleySatakeGramReduction A F S) :
    RAMANUJAN_GL S → GRAND_RH_PLUS F :=
  RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_ASYMPTOTIC_SATAKE_GRAM_REDUCTION
    A F S (asymptoticReductionOfPrimeWindow A F S P)

/-- The selected Cayley package and Langlands family used by the sharp-cutoff
master. -/
abbrev sharpCayleyIdentities : IdentityPackage :=
  PotentiallyATierableUniversalClosure.cayleyIdentities

abbrev sharpLanglandsFamily : LanglandsFamily :=
  selectedConditions.forward.langlandsFamily

/-- Existing HVR-Satake transport gives the forward implication; a prime-window
positive Gram reduction gives the reverse implication. -/
theorem GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_PRIME_WINDOW_REDUCTION
    (C : SharpCutoffMasterConditions)
    [DecidableEq C.Place]
    (P : PrimeWindowPositiveCayleySatakeGramReduction
      sharpCayleyIdentities sharpLanglandsFamily C.satake) :
    GRAND_RH_PLUS sharpLanglandsFamily ↔ RAMANUJAN_GL C.satake := by
  constructor
  · exact GRAND_RH_TO_RAMANUJAN_OF_HVR_SATAKE_COFINAL_TRANSPORT
      registeredHVR sharpLanglandsFamily C.satake
      C.hvrTransport C.centralCharacterUnitary
  · exact RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_PRIME_WINDOW_SATAKE_GRAM_REDUCTION
      sharpCayleyIdentities sharpLanglandsFamily C.satake P

/-- Replacement atlas attached to the literal AHVRPNT sharp-cutoff master. -/
structure SharpCutoffPrimeWindowReplacementAtlas
    (C : SharpCutoffMasterConditions) where
  primitiveGRHIffRamanujan :
    PoissonLelong.PrimitiveDirichletGRH ↔ RAMANUJAN_GL C.satake
  finiteFactorizationIffRamanujan :
    registeredDirichlet.closure.finiteDirichletFactorizationGRH ↔
      RAMANUJAN_GL C.satake
  dedekindIffRamanujan :
    DEDEKIND_RH selectedConditions.forward.dedekindFamily ↔
      RAMANUJAN_GL C.satake
  grandIffRamanujan :
    GRAND_RH_PLUS sharpLanglandsFamily ↔ RAMANUJAN_GL C.satake
  universalIffRamanujan :
    UNIVERSAL_RH_PLUS selectedConditions.forward.universalFamily ↔
      RAMANUJAN_GL C.satake
  globalConservationIffRamanujan :
    GlobalConservation C.globalAdapter ↔ RAMANUJAN_GL C.satake
  universalConservationIffRamanujan :
    GlobalConservation C.universalAdapter ↔ RAMANUJAN_GL C.satake
  localConservationIffRamanujan :
    LocalConservation C.localAdapter ↔ RAMANUJAN_GL C.satake
  globalLocalConservationIffRamanujan :
    GLOBAL_LOCAL_PLSI_CONSERVATION C.globalAdapter C.localAdapter ↔
      RAMANUJAN_GL C.satake

/-- Construct the complete sharp-cutoff replacement atlas. -/
def sharpCutoffPrimeWindowReplacementAtlas
    (C : SharpCutoffMasterConditions)
    [DecidableEq C.Place]
    (P : PrimeWindowPositiveCayleySatakeGramReduction
      sharpCayleyIdentities sharpLanglandsFamily C.satake) :
    SharpCutoffPrimeWindowReplacementAtlas C := by
  let hGrand :
      GRAND_RH_PLUS sharpLanglandsFamily ↔ RAMANUJAN_GL C.satake :=
    GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_PRIME_WINDOW_REDUCTION C P
  let hPrimitive :
      PoissonLelong.PrimitiveDirichletGRH ↔ RAMANUJAN_GL C.satake :=
    (AHVRPNT_DIRICHLET_DEDEKIND_GRAND_EQUIVALENCE C).trans hGrand
  let hFinite :
      registeredDirichlet.closure.finiteDirichletFactorizationGRH ↔
        RAMANUJAN_GL C.satake :=
    (registeredDirichlet.closure.primitiveGRH_iff_finiteFactorizationGRH.symm.trans
      C.dirichletIdentification.exact.symm).trans hPrimitive
  let hDedekind :
      DEDEKIND_RH selectedConditions.forward.dedekindFamily ↔
        RAMANUJAN_GL C.satake :=
    selectedConditions.fullEquivalenceChain.grandRHPlus_iff_dedekindRH.symm.trans
      hGrand
  let hUniversal :
      UNIVERSAL_RH_PLUS selectedConditions.forward.universalFamily ↔
        RAMANUJAN_GL C.satake :=
    selectedConditions.fullEquivalenceChain.universalRHPlus_iff_grandRHPlus.trans
      hGrand
  let hGlobal :
      GlobalConservation C.globalAdapter ↔ RAMANUJAN_GL C.satake :=
    (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
      sharpLanglandsFamily C.globalAdapter).trans hGrand
  let hUniversalConservation :
      GlobalConservation C.universalAdapter ↔ RAMANUJAN_GL C.satake :=
    (PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH
      selectedConditions.forward.universalFamily C.universalAdapter).trans
        hUniversal
  let hLocal :
      LocalConservation C.localAdapter ↔ RAMANUJAN_GL C.satake :=
    PLSI_LOCAL_FAMILY_CONSERVATION_IFF_RAMANUJAN_GL
      C.satake C.localAdapter
  let hGlobalLocal :
      GLOBAL_LOCAL_PLSI_CONSERVATION C.globalAdapter C.localAdapter ↔
        RAMANUJAN_GL C.satake := by
    constructor
    · intro h
      exact (GLOBAL_LOCAL_PLSI_CONSERVATION_IFF_GRAND_RH_AND_RAMANUJAN
        sharpLanglandsFamily C.satake C.globalAdapter C.localAdapter).mp h |>.2
    · intro h
      exact (GLOBAL_LOCAL_PLSI_CONSERVATION_IFF_GRAND_RH_AND_RAMANUJAN
        sharpLanglandsFamily C.satake C.globalAdapter C.localAdapter).mpr
          ⟨hGrand.mpr h, h⟩
  exact
    { primitiveGRHIffRamanujan := hPrimitive
      finiteFactorizationIffRamanujan := hFinite
      dedekindIffRamanujan := hDedekind
      grandIffRamanujan := hGrand
      universalIffRamanujan := hUniversal
      globalConservationIffRamanujan := hGlobal
      universalConservationIffRamanujan := hUniversalConservation
      localConservationIffRamanujan := hLocal
      globalLocalConservationIffRamanujan := hGlobalLocal }

/-- Under the prime-window positive Gram reduction, Ramanujan alone reconstructs
the entire literal sharp-cutoff master conclusion bundle. -/
def masterConclusionsOfRamanujan
    (C : SharpCutoffMasterConditions)
    [DecidableEq C.Place]
    (P : PrimeWindowPositiveCayleySatakeGramReduction
      sharpCayleyIdentities sharpLanglandsFamily C.satake)
    (hRamanujan : RAMANUJAN_GL C.satake) :
    MasterConclusions C := by
  let E := sharpCutoffPrimeWindowReplacementAtlas C P
  have hPrimitive : PoissonLelong.PrimitiveDirichletGRH :=
    E.primitiveGRHIffRamanujan.mpr hRamanujan
  have hRegistered : registeredDirichlet.closure.primitiveGRH :=
    C.dirichletIdentification.exact.mp hPrimitive
  have hFinite : registeredDirichlet.closure.finiteDirichletFactorizationGRH :=
    registeredDirichlet.closure.primitiveGRH_iff_finiteFactorizationGRH.mp
      hRegistered
  have hDedekind :
      DEDEKIND_RH selectedConditions.forward.dedekindFamily :=
    E.dedekindIffRamanujan.mpr hRamanujan
  have hGrand : GRAND_RH_PLUS sharpLanglandsFamily :=
    E.grandIffRamanujan.mpr hRamanujan
  have hUniversal :
      UNIVERSAL_RH_PLUS selectedConditions.forward.universalFamily :=
    E.universalIffRamanujan.mpr hRamanujan
  have hGlobal : GlobalConservation C.globalAdapter :=
    E.globalConservationIffRamanujan.mpr hRamanujan
  have hUniversalConservation : GlobalConservation C.universalAdapter :=
    E.universalConservationIffRamanujan.mpr hRamanujan
  have hLocal : LocalConservation C.localAdapter :=
    E.localConservationIffRamanujan.mpr hRamanujan
  have hGlobalLocal :
      GLOBAL_LOCAL_PLSI_CONSERVATION C.globalAdapter C.localAdapter :=
    E.globalLocalConservationIffRamanujan.mpr hRamanujan
  exact
    ⟨hPrimitive, hRegistered, hFinite, hDedekind, hGrand, hUniversal,
      hGlobal, hUniversalConservation, hRamanujan, hLocal, hGlobalLocal⟩

end SoftATierAHVRPNTPrimeWindowSatakeGramReduction
end LanglandsAssembly
