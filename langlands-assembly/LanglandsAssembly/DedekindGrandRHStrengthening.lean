import LanglandsAssembly.DedekindGrandRHBridge

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierGrandRHStructural

/-!
# Strengthened B-Tier Dedekind--GrandRH bridge atlas

The original bridge uses one positive Cayley-defect domination witness and one
zero-preserving Dedekind subfamily embedding.  This file factors that bridge
through its exact logical middle node and supplies two stronger constructive
routes:

* matching-real-part zero cover;
* finite positive decomposition into genuine Dedekind zero defects.

Every route remains conditional.  No inhabitant of a cover, decomposition, or
transport structure is manufactured here.
-/

/-- The reduced middle node: Dedekind zero loss transports to family zero loss. -/
structure DedekindCayleyTransport
    (A : IdentityPackage) (K : DedekindFamily)
    (F : LanglandsFamily) where
  forward :
    DedekindCayleyZeroLoss A K → FamilyCayleyZeroLoss A F

/-- The exact Cayley-normal form of a Dedekind--GrandRH equivalence. -/
def DedekindGrandRHCayleyBridge
    (A : IdentityPackage) (K : DedekindFamily)
    (F : LanglandsFamily) : Prop :=
  FamilyCayleyZeroLoss A F ↔ DedekindCayleyZeroLoss A K

/-- A zero-preserving Dedekind subfamily transports family zero loss back. -/
theorem FAMILY_CAYLEY_ZERO_LOSS_TO_DEDEKIND_CAYLEY_ZERO_LOSS
    {A : IdentityPackage} {K : DedekindFamily}
    {F : LanglandsFamily}
    (E : DedekindSubfamilyEmbedding K F)
    (hFamily : FamilyCayleyZeroLoss A F) :
    DedekindCayleyZeroLoss A K := by
  intro L ρ hρ
  exact hFamily (E.embed L) ρ (E.zero_preserving L ρ hρ)

/-- Forward Cayley transport plus the subfamily embedding gives the full bridge. -/
theorem DEDEKIND_GRAND_RH_CAYLEY_BRIDGE_OF_TRANSPORT_AND_EMBEDDING
    {A : IdentityPackage} {K : DedekindFamily}
    {F : LanglandsFamily}
    (T : DedekindCayleyTransport A K F)
    (E : DedekindSubfamilyEmbedding K F) :
    DedekindGrandRHCayleyBridge A K F := by
  constructor
  · exact FAMILY_CAYLEY_ZERO_LOSS_TO_DEDEKIND_CAYLEY_ZERO_LOSS E
  · exact T.forward

/--
The desired RH equivalence is itself equivalent to the reduced Cayley bridge.
This is the precise point at which the A-Tier identities remove all RH syntax.
-/
theorem GRAND_RH_PLUS_IFF_DEDEKIND_RH_iff_cayleyBridge
    (A : IdentityPackage) (K : DedekindFamily)
    (F : LanglandsFamily) :
    (GRAND_RH_PLUS F ↔ DEDEKIND_RH K) ↔
      DedekindGrandRHCayleyBridge A K F := by
  constructor
  · intro hEquiv
    constructor
    · intro hFamily
      have hGrand : GRAND_RH_PLUS F :=
        (GRAND_RH_PLUS_iff_familyCayleyZeroLoss A F).2 hFamily
      have hDedekind : DEDEKIND_RH K := hEquiv.mp hGrand
      exact (DEDEKIND_RH_iff_cayleyZeroLoss A K).1 hDedekind
    · intro hDedekindLoss
      have hDedekind : DEDEKIND_RH K :=
        (DEDEKIND_RH_iff_cayleyZeroLoss A K).2 hDedekindLoss
      have hGrand : GRAND_RH_PLUS F := hEquiv.mpr hDedekind
      exact (GRAND_RH_PLUS_iff_familyCayleyZeroLoss A F).1 hGrand
  · intro hBridge
    constructor
    · intro hGrand
      have hFamily : FamilyCayleyZeroLoss A F :=
        (GRAND_RH_PLUS_iff_familyCayleyZeroLoss A F).1 hGrand
      have hDedekindLoss : DedekindCayleyZeroLoss A K :=
        hBridge.mp hFamily
      exact (DEDEKIND_RH_iff_cayleyZeroLoss A K).2 hDedekindLoss
    · intro hDedekind
      have hDedekindLoss : DedekindCayleyZeroLoss A K :=
        (DEDEKIND_RH_iff_cayleyZeroLoss A K).1 hDedekind
      have hFamily : FamilyCayleyZeroLoss A F :=
        hBridge.mpr hDedekindLoss
      exact (GRAND_RH_PLUS_iff_familyCayleyZeroLoss A F).2 hFamily

/-- The minimal reduced B-Tier bridge theorem. -/
theorem GRAND_RH_PLUS_IFF_DEDEKIND_RH_OF_CAYLEY_TRANSPORT
    (A : IdentityPackage)
    {K : DedekindFamily} {F : LanglandsFamily}
    (T : DedekindCayleyTransport A K F)
    (E : DedekindSubfamilyEmbedding K F) :
    GRAND_RH_PLUS F ↔ DEDEKIND_RH K :=
  (GRAND_RH_PLUS_IFF_DEDEKIND_RH_iff_cayleyBridge A K F).2
    (DEDEKIND_GRAND_RH_CAYLEY_BRIDGE_OF_TRANSPORT_AND_EMBEDDING T E)

/-- The original positive domination route factors through Cayley transport. -/
def PositiveDedekindCayleyReduction.toCayleyTransport
    {A : IdentityPackage} {K : DedekindFamily}
    {F : LanglandsFamily}
    (R : PositiveDedekindCayleyReduction A K F) :
    DedekindCayleyTransport A K F where
  forward := by
    intro hDedekindLoss D ρ hρ
    rcases R.dominate D ρ hρ with
      ⟨L, ζ, hζ, hnonnegative, hdominated⟩
    have hζzero : A.cayleyDefect ζ.re = 0 :=
      hDedekindLoss L ζ hζ
    rw [hζzero] at hdominated
    exact le_antisymm hdominated hnonnegative

/-- Re-expression of the original bridge through the reduced middle node. -/
theorem GRAND_RH_PLUS_IFF_DEDEKIND_RH_OF_POSITIVE_REDUCTION
    (A : IdentityPackage)
    {K : DedekindFamily} {F : LanglandsFamily}
    (R : PositiveDedekindCayleyReduction A K F)
    (E : DedekindSubfamilyEmbedding K F) :
    GRAND_RH_PLUS F ↔ DEDEKIND_RH K :=
  GRAND_RH_PLUS_IFF_DEDEKIND_RH_OF_CAYLEY_TRANSPORT
    A R.toCayleyTransport E

/-- Every family zero is literally a nontrivial Dedekind zero. -/
structure DedekindExactZeroCover
    (K : DedekindFamily) (F : LanglandsFamily) where
  cover :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ →
        ∃ L : K.Field, ∃ ζ : ℂ,
          K.nontrivialZero L ζ ∧ ρ = ζ

/-- Every family zero has the real part of a nontrivial Dedekind zero. -/
structure DedekindRealPartZeroCover
    (K : DedekindFamily) (F : LanglandsFamily) where
  cover :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ →
        ∃ L : K.Field, ∃ ζ : ℂ,
          K.nontrivialZero L ζ ∧ ρ.re = ζ.re

/-- Literal zero cover implies the weaker real-part cover needed by RH. -/
def DedekindExactZeroCover.toRealPartZeroCover
    {K : DedekindFamily} {F : LanglandsFamily}
    (C : DedekindExactZeroCover K F) :
    DedekindRealPartZeroCover K F where
  cover := by
    intro D ρ hρ
    rcases C.cover D ρ hρ with ⟨L, ζ, hζ, hEq⟩
    exact ⟨L, ζ, hζ, congrArg Complex.re hEq⟩

/-- A real-part zero cover supplies Cayley transport for every identity package. -/
def DedekindRealPartZeroCover.toCayleyTransport
    {K : DedekindFamily} {F : LanglandsFamily}
    (C : DedekindRealPartZeroCover K F)
    (A : IdentityPackage) :
    DedekindCayleyTransport A K F where
  forward := by
    intro hDedekindLoss D ρ hρ
    rcases C.cover D ρ hρ with ⟨L, ζ, hζ, hReal⟩
    calc
      A.cayleyDefect ρ.re = A.cayleyDefect ζ.re :=
        congrArg A.cayleyDefect hReal
      _ = 0 := hDedekindLoss L ζ hζ

/-- Dedekind RH directly propagates across a real-part zero cover. -/
theorem DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_REAL_PART_ZERO_COVER
    {K : DedekindFamily} {F : LanglandsFamily}
    (C : DedekindRealPartZeroCover K F)
    (hDedekind : DEDEKIND_RH K) :
    GRAND_RH_PLUS F := by
  intro D ρ hρ
  rcases C.cover D ρ hρ with ⟨L, ζ, hζ, hReal⟩
  exact hReal.trans (hDedekind L ζ hζ)

/-- A real-part cover and the exact subfamily embedding give the RH equivalence. -/
theorem GRAND_RH_PLUS_IFF_DEDEKIND_RH_OF_REAL_PART_ZERO_COVER
    {K : DedekindFamily} {F : LanglandsFamily}
    (C : DedekindRealPartZeroCover K F)
    (E : DedekindSubfamilyEmbedding K F) :
    GRAND_RH_PLUS F ↔ DEDEKIND_RH K := by
  constructor
  · exact GRAND_RH_PLUS_TO_DEDEKIND_RH E
  · exact DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_REAL_PART_ZERO_COVER C

/-- Literal zero cover is a fortiori sufficient. -/
theorem GRAND_RH_PLUS_IFF_DEDEKIND_RH_OF_EXACT_ZERO_COVER
    {K : DedekindFamily} {F : LanglandsFamily}
    (C : DedekindExactZeroCover K F)
    (E : DedekindSubfamilyEmbedding K F) :
    GRAND_RH_PLUS F ↔ DEDEKIND_RH K :=
  GRAND_RH_PLUS_IFF_DEDEKIND_RH_OF_REAL_PART_ZERO_COVER
    C.toRealPartZeroCover E

/-- One positive weighted term supported on a genuine Dedekind zero. -/
structure DedekindCayleyTerm (K : DedekindFamily) where
  field : K.Field
  zero : ℂ
  weight : ℝ
  zero_mem : K.nontrivialZero field zero
  weight_nonnegative : 0 ≤ weight

/--
Every family-zero defect is a finite positive linear combination of genuine
Dedekind-zero defects.
-/
structure FinitePositiveDedekindCayleyDecomposition
    (A : IdentityPackage) (K : DedekindFamily)
    (F : LanglandsFamily) where
  terms :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ → List (DedekindCayleyTerm K)
  defect_eq_sum :
    ∀ (D : F.Datum) (ρ : ℂ)
      (hρ : F.nontrivialZero D ρ),
      A.cayleyDefect ρ.re =
        ((terms D ρ hρ).map (fun term =>
          term.weight * A.cayleyDefect term.zero.re)).sum

/-- A list of genuine Dedekind terms has zero defect sum under Dedekind loss. -/
theorem dedekindCayleyTerm_sum_eq_zero
    {A : IdentityPackage} {K : DedekindFamily}
    (hDedekindLoss : DedekindCayleyZeroLoss A K)
    (terms : List (DedekindCayleyTerm K)) :
    (terms.map (fun term =>
      term.weight * A.cayleyDefect term.zero.re)).sum = 0 := by
  induction terms with
  | nil => simp
  | cons term terms ih =>
      have hzero : A.cayleyDefect term.zero.re = 0 :=
        hDedekindLoss term.field term.zero term.zero_mem
      simp [hzero, ih]

/-- A finite positive defect decomposition supplies the reduced transport. -/
def FinitePositiveDedekindCayleyDecomposition.toCayleyTransport
    {A : IdentityPackage} {K : DedekindFamily}
    {F : LanglandsFamily}
    (R : FinitePositiveDedekindCayleyDecomposition A K F) :
    DedekindCayleyTransport A K F where
  forward := by
    intro hDedekindLoss D ρ hρ
    calc
      A.cayleyDefect ρ.re =
          ((R.terms D ρ hρ).map (fun term =>
            term.weight * A.cayleyDefect term.zero.re)).sum :=
        R.defect_eq_sum D ρ hρ
      _ = 0 :=
        dedekindCayleyTerm_sum_eq_zero hDedekindLoss (R.terms D ρ hρ)

/-- The finite positive decomposition route closes the same RH equivalence. -/
theorem GRAND_RH_PLUS_IFF_DEDEKIND_RH_OF_FINITE_POSITIVE_DECOMPOSITION
    (A : IdentityPackage)
    {K : DedekindFamily} {F : LanglandsFamily}
    (R : FinitePositiveDedekindCayleyDecomposition A K F)
    (E : DedekindSubfamilyEmbedding K F) :
    GRAND_RH_PLUS F ↔ DEDEKIND_RH K :=
  GRAND_RH_PLUS_IFF_DEDEKIND_RH_OF_CAYLEY_TRANSPORT
    A R.toCayleyTransport E

/-- The strengthened routes instantiated by the allowed A-Tier identity adapter. -/
theorem A_TIER_GRAND_RH_PLUS_IFF_DEDEKIND_RH_OF_FINITE_DECOMPOSITION
    {K : DedekindFamily} {F : LanglandsFamily}
    (R : FinitePositiveDedekindCayleyDecomposition
      ATierGrandRHStructural.identities K F)
    (E : DedekindSubfamilyEmbedding K F) :
    GRAND_RH_PLUS F ↔ DEDEKIND_RH K :=
  GRAND_RH_PLUS_IFF_DEDEKIND_RH_OF_FINITE_POSITIVE_DECOMPOSITION
    ATierGrandRHStructural.identities R E

end LanglandsAssembly
