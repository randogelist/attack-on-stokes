import LanglandsAssembly.GrandRHEquivalences

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierGrandRHStructural

/-!
# Universal completed-L to GrandRH-plus bridge

This module introduces the universal completed-L node and removes its RH syntax
through the same Cayley zero-loss identity package already used by the abstract
Langlands family.  The generic equivalences below are theorem-parametric in the
identity package.  No universal family and no cross-family bridge are asserted
here.
-/

/-- An abstract family of all admitted completed global L-objects. -/
structure UniversalCompletedLFamily where
  Object : Type
  nontrivialZero : Object → ℂ → Prop

/-- Universal RH-plus for every object represented by the universal family. -/
def UNIVERSAL_RH_PLUS (U : UniversalCompletedLFamily) : Prop :=
  ∀ L : U.Object, ∀ ρ : ℂ,
    U.nontrivialZero L ρ → ρ.re = (1 : ℝ) / 2

/-- Every nontrivial universal zero has zero Cayley defect. -/
def UniversalCayleyZeroLoss
    (A : IdentityPackage) (U : UniversalCompletedLFamily) : Prop :=
  ∀ L : U.Object, ∀ ρ : ℂ,
    U.nontrivialZero L ρ → A.cayleyDefect ρ.re = 0

/-- Universal RH-plus is exactly universal-family Cayley zero loss. -/
theorem UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss
    (A : IdentityPackage) (U : UniversalCompletedLFamily) :
    UNIVERSAL_RH_PLUS U ↔ UniversalCayleyZeroLoss A U := by
  constructor
  · intro hRH L ρ hρ
    exact (A.cayleyDefect_eq_zero_iff ρ.re).2 (hRH L ρ hρ)
  · intro hLoss L ρ hρ
    exact (A.cayleyDefect_eq_zero_iff ρ.re).1 (hLoss L ρ hρ)

/-- Every Grand/Langlands datum embeds as an exact zero-preserving universal object. -/
structure GrandSubfamilyEmbedding
    (F : LanglandsFamily) (U : UniversalCompletedLFamily) where
  embed : F.Datum → U.Object
  zero_preserving :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ → U.nontrivialZero (embed D) ρ

/-- Universal zero loss restricts to Grand-family zero loss. -/
theorem UNIVERSAL_CAYLEY_ZERO_LOSS_TO_FAMILY_CAYLEY_ZERO_LOSS
    {A : IdentityPackage} {U : UniversalCompletedLFamily}
    {F : LanglandsFamily}
    (E : GrandSubfamilyEmbedding F U)
    (hUniversal : UniversalCayleyZeroLoss A U) :
    FamilyCayleyZeroLoss A F := by
  intro D ρ hρ
  exact hUniversal (E.embed D) ρ (E.zero_preserving D ρ hρ)

/-- Universal RH-plus restricts to GrandRH-plus. -/
theorem UNIVERSAL_RH_PLUS_TO_GRAND_RH_PLUS
    {U : UniversalCompletedLFamily} {F : LanglandsFamily}
    (E : GrandSubfamilyEmbedding F U)
    (hUniversal : UNIVERSAL_RH_PLUS U) :
    GRAND_RH_PLUS F := by
  intro D ρ hρ
  exact hUniversal (E.embed D) ρ (E.zero_preserving D ρ hρ)

/-- The nontrivial reverse bridge: Grand-family zero loss covers the universal family. -/
structure GrandToUniversalCayleyTransport
    (A : IdentityPackage) (F : LanglandsFamily)
    (U : UniversalCompletedLFamily) where
  forward :
    FamilyCayleyZeroLoss A F → UniversalCayleyZeroLoss A U

/-- A Grand-to-universal Cayley transport lifts GrandRH-plus to universal RH-plus. -/
theorem GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS
    (A : IdentityPackage)
    {U : UniversalCompletedLFamily} {F : LanglandsFamily}
    (T : GrandToUniversalCayleyTransport A F U)
    (hGrand : GRAND_RH_PLUS F) :
    UNIVERSAL_RH_PLUS U := by
  have hFamily : FamilyCayleyZeroLoss A F :=
    (GRAND_RH_PLUS_iff_familyCayleyZeroLoss A F).1 hGrand
  have hUniversal : UniversalCayleyZeroLoss A U :=
    T.forward hFamily
  exact
    (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss A U).2 hUniversal

/-- The reduced Cayley-normal form of Universal-RH-plus ↔ GrandRH-plus. -/
def UniversalGrandRHCayleyBridge
    (A : IdentityPackage) (U : UniversalCompletedLFamily)
    (F : LanglandsFamily) : Prop :=
  UniversalCayleyZeroLoss A U ↔ FamilyCayleyZeroLoss A F

/-- Transport plus exact Grand subfamily embedding gives the full Cayley bridge. -/
theorem UNIVERSAL_GRAND_RH_CAYLEY_BRIDGE_OF_TRANSPORT_AND_EMBEDDING
    {A : IdentityPackage} {U : UniversalCompletedLFamily}
    {F : LanglandsFamily}
    (T : GrandToUniversalCayleyTransport A F U)
    (E : GrandSubfamilyEmbedding F U) :
    UniversalGrandRHCayleyBridge A U F := by
  constructor
  · exact UNIVERSAL_CAYLEY_ZERO_LOSS_TO_FAMILY_CAYLEY_ZERO_LOSS E
  · exact T.forward

/--
The Universal/Grand RH equivalence is itself equivalent to the reduced Cayley
bridge.  This is the exact A-Tierable endpoint: all remaining content is the
cross-family zero-loss identification.
-/
theorem UNIVERSAL_RH_PLUS_IFF_GRAND_RH_PLUS_iff_cayleyBridge
    (A : IdentityPackage) (U : UniversalCompletedLFamily)
    (F : LanglandsFamily) :
    (UNIVERSAL_RH_PLUS U ↔ GRAND_RH_PLUS F) ↔
      UniversalGrandRHCayleyBridge A U F := by
  constructor
  · intro hEquiv
    constructor
    · intro hUniversalLoss
      have hUniversal : UNIVERSAL_RH_PLUS U :=
        (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss A U).2
          hUniversalLoss
      have hGrand : GRAND_RH_PLUS F := hEquiv.mp hUniversal
      exact (GRAND_RH_PLUS_iff_familyCayleyZeroLoss A F).1 hGrand
    · intro hFamilyLoss
      have hGrand : GRAND_RH_PLUS F :=
        (GRAND_RH_PLUS_iff_familyCayleyZeroLoss A F).2 hFamilyLoss
      have hUniversal : UNIVERSAL_RH_PLUS U := hEquiv.mpr hGrand
      exact
        (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss A U).1 hUniversal
  · intro hBridge
    constructor
    · intro hUniversal
      have hUniversalLoss : UniversalCayleyZeroLoss A U :=
        (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss A U).1 hUniversal
      have hFamilyLoss : FamilyCayleyZeroLoss A F :=
        hBridge.mp hUniversalLoss
      exact (GRAND_RH_PLUS_iff_familyCayleyZeroLoss A F).2 hFamilyLoss
    · intro hGrand
      have hFamilyLoss : FamilyCayleyZeroLoss A F :=
        (GRAND_RH_PLUS_iff_familyCayleyZeroLoss A F).1 hGrand
      have hUniversalLoss : UniversalCayleyZeroLoss A U :=
        hBridge.mpr hFamilyLoss
      exact
        (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss A U).2
          hUniversalLoss

/-- A reduced Cayley bridge closes Universal-RH-plus ↔ GrandRH-plus. -/
theorem UNIVERSAL_RH_PLUS_IFF_GRAND_RH_PLUS_OF_CAYLEY_BRIDGE
    (A : IdentityPackage)
    {U : UniversalCompletedLFamily} {F : LanglandsFamily}
    (B : UniversalGrandRHCayleyBridge A U F) :
    UNIVERSAL_RH_PLUS U ↔ GRAND_RH_PLUS F :=
  (UNIVERSAL_RH_PLUS_IFF_GRAND_RH_PLUS_iff_cayleyBridge A U F).2 B

/-- Transport and embedding close Universal-RH-plus ↔ GrandRH-plus. -/
theorem UNIVERSAL_RH_PLUS_IFF_GRAND_RH_PLUS_OF_TRANSPORT_AND_EMBEDDING
    (A : IdentityPackage)
    {U : UniversalCompletedLFamily} {F : LanglandsFamily}
    (T : GrandToUniversalCayleyTransport A F U)
    (E : GrandSubfamilyEmbedding F U) :
    UNIVERSAL_RH_PLUS U ↔ GRAND_RH_PLUS F :=
  UNIVERSAL_RH_PLUS_IFF_GRAND_RH_PLUS_OF_CAYLEY_BRIDGE A
    (UNIVERSAL_GRAND_RH_CAYLEY_BRIDGE_OF_TRANSPORT_AND_EMBEDDING T E)

end LanglandsAssembly
