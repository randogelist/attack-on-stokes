import LanglandsAssembly.GrandRHEquivalences

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierGrandRHStructural

/-- An abstract family of Dedekind zeta data and their nontrivial zeros. -/
structure DedekindFamily where
  Field : Type
  nontrivialZero : Field → ℂ → Prop

/-- Dedekind RH for every field represented by the abstract Dedekind family. -/
def DEDEKIND_RH (K : DedekindFamily) : Prop :=
  ∀ L : K.Field, ∀ ρ : ℂ,
    K.nontrivialZero L ρ → ρ.re = (1 : ℝ) / 2

/-- Every nontrivial Dedekind zero has zero Cayley defect. -/
def DedekindCayleyZeroLoss
    (A : IdentityPackage) (K : DedekindFamily) : Prop :=
  ∀ L : K.Field, ∀ ρ : ℂ,
    K.nontrivialZero L ρ → A.cayleyDefect ρ.re = 0

/-- Dedekind RH is exactly Dedekind-family Cayley zero loss. -/
theorem DEDEKIND_RH_iff_cayleyZeroLoss
    (A : IdentityPackage) (K : DedekindFamily) :
    DEDEKIND_RH K ↔ DedekindCayleyZeroLoss A K := by
  constructor
  · intro hRH L ρ hρ
    exact (A.cayleyDefect_eq_zero_iff ρ.re).2 (hRH L ρ hρ)
  · intro hLoss L ρ hρ
    exact (A.cayleyDefect_eq_zero_iff ρ.re).1 (hLoss L ρ hρ)

/--
B-Tier positive reduction: every Langlands zero defect is nonnegative and is
bounded above by the defect of a genuine Dedekind zero.  Consequently no signed
cancellation is available in the transfer.
-/
structure PositiveDedekindCayleyReduction
    (A : IdentityPackage) (K : DedekindFamily)
    (F : LanglandsFamily) where
  dominate :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ →
        ∃ L : K.Field, ∃ ζ : ℂ,
          K.nontrivialZero L ζ ∧
          0 ≤ A.cayleyDefect ρ.re ∧
          A.cayleyDefect ρ.re ≤ A.cayleyDefect ζ.re

/-- A positive Dedekind reduction transports Dedekind RH to family zero loss. -/
theorem DEDEKIND_RH_TO_FAMILY_CAYLEY_ZERO_LOSS
    {A : IdentityPackage} {K : DedekindFamily}
    {F : LanglandsFamily}
    (R : PositiveDedekindCayleyReduction A K F)
    (hDedekind : DEDEKIND_RH K) :
    FamilyCayleyZeroLoss A F := by
  intro D ρ hρ
  rcases R.dominate D ρ hρ with
    ⟨L, ζ, hζ, hnonneg, hdominated⟩
  have hζline : ζ.re = (1 : ℝ) / 2 :=
    hDedekind L ζ hζ
  have hζzero : A.cayleyDefect ζ.re = 0 :=
    (A.cayleyDefect_eq_zero_iff ζ.re).2 hζline
  rw [hζzero] at hdominated
  exact le_antisymm hdominated hnonneg

/-- A positive Dedekind reduction transports Dedekind RH to GrandRH-plus. -/
theorem DEDEKIND_RH_TO_GRAND_RH_PLUS
    {A : IdentityPackage} {K : DedekindFamily}
    {F : LanglandsFamily}
    (R : PositiveDedekindCayleyReduction A K F)
    (hDedekind : DEDEKIND_RH K) :
    GRAND_RH_PLUS F :=
  (GRAND_RH_PLUS_iff_familyCayleyZeroLoss A F).2
    (DEDEKIND_RH_TO_FAMILY_CAYLEY_ZERO_LOSS R hDedekind)

/-- Every Dedekind datum embeds as an exact zero-preserving Langlands datum. -/
structure DedekindSubfamilyEmbedding
    (K : DedekindFamily) (F : LanglandsFamily) where
  embed : K.Field → F.Datum
  zero_preserving :
    ∀ L : K.Field, ∀ ρ : ℂ,
      K.nontrivialZero L ρ → F.nontrivialZero (embed L) ρ

/-- A zero-preserving Dedekind subfamily extracts Dedekind RH from GrandRH-plus. -/
theorem GRAND_RH_PLUS_TO_DEDEKIND_RH
    {K : DedekindFamily} {F : LanglandsFamily}
    (E : DedekindSubfamilyEmbedding K F)
    (hGrand : GRAND_RH_PLUS F) :
    DEDEKIND_RH K := by
  intro L ρ hρ
  exact hGrand (E.embed L) ρ (E.zero_preserving L ρ hρ)

/--
The assembled B-Tier bridge: positive reduction gives the forward implication
and exact Dedekind subfamily embedding gives the reverse implication.
-/
theorem GRAND_RH_PLUS_IFF_DEDEKIND_RH
    (A : IdentityPackage)
    {K : DedekindFamily} {F : LanglandsFamily}
    (R : PositiveDedekindCayleyReduction A K F)
    (E : DedekindSubfamilyEmbedding K F) :
    GRAND_RH_PLUS F ↔ DEDEKIND_RH K := by
  constructor
  · exact GRAND_RH_PLUS_TO_DEDEKIND_RH E
  · exact DEDEKIND_RH_TO_GRAND_RH_PLUS R

/-- The bridge instantiated with the allowed A-Tier structural identity adapter. -/
theorem A_TIER_GRAND_RH_PLUS_IFF_DEDEKIND_RH
    {K : DedekindFamily} {F : LanglandsFamily}
    (R : PositiveDedekindCayleyReduction
      ATierGrandRHStructural.identities K F)
    (E : DedekindSubfamilyEmbedding K F) :
    GRAND_RH_PLUS F ↔ DEDEKIND_RH K :=
  GRAND_RH_PLUS_IFF_DEDEKIND_RH
    ATierGrandRHStructural.identities R E

end LanglandsAssembly
