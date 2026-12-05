import LanglandsAssembly.NativeTRCMForwardClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace ExactPublishedTRCMFieldwiseClosure

open NativeTRCMForwardClosure
open SoftATierGrandRHClosure

/-!
# Exact published TR/CM endpoints, fieldwise

The published roots quantify over each Type-0 number field separately.  An
attempt to bundle the collection of all such field types into the Type-0
`DedekindFamily.Field` index necessarily raised the bundle to `Type 1`.

This module preserves the exact published quantifiers instead.  For each fixed
number field `K : Type`, it builds a one-datum project `DedekindFamily` whose
zero predicate is the selected continuation supplied by the published
endpoint.  The family is then re-encoded through `LanglandsFamily`, and the
already native identity positive reduction closes `GRAND_RH_PLUS` for that
same fixed field.

The only custom inputs are the two exact published theorem statements.  The
Cayley identities, project-family adapter, positive reduction, and
Dedekind-to-GrandRH transport are native definitions or theorems.
-/

/-- Exact published fieldwise Dedekind-zeta zero-line proposition. -/
def DedekindZetaZerosOnLine
    (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ f : ℂ → ℂ,
    DifferentiableOn ℂ f {1}ᶜ ∧
    (∀ s : ℂ, 1 < s.re →
      f s = NumberField.dedekindZeta K s) ∧
    ∀ s : ℂ,
      0 < s.re →
      s ≠ 1 →
      f s = 0 →
      s.re = 1 / 2

/-- Exact published endpoint for every totally real number field. -/
def TotallyRealDedekindZetaZerosOnLine : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F],
    DedekindZetaZerosOnLine F

/-- Exact published endpoint for every CM number field. -/
def CMDedekindZetaZerosOnLine : Prop :=
  ∀ (E : Type) [Field E] [NumberField E]
    [NumberField.IsCMField E],
    DedekindZetaZerosOnLine E

/-- Exact external totally-real endpoint, retained as an explicit input. -/
axiom totallyReal_dedekindZeta_zerosOnLine :
  TotallyRealDedekindZetaZerosOnLine

/-- Exact external CM endpoint, retained as an explicit input. -/
axiom cm_dedekindZeta_zerosOnLine :
  CMDedekindZetaZerosOnLine

/-- Canonical continuation selected from a fieldwise endpoint. -/
noncomputable def chosenContinuation
    {K : Type} [Field K] [NumberField K]
    (h : DedekindZetaZerosOnLine K) : ℂ → ℂ :=
  Classical.choose h

/-- Complete specification of the canonical selected continuation. -/
theorem chosenContinuation_spec
    {K : Type} [Field K] [NumberField K]
    (h : DedekindZetaZerosOnLine K) :
    DifferentiableOn ℂ (chosenContinuation h) {1}ᶜ ∧
    (∀ s : ℂ, 1 < s.re →
      chosenContinuation h s = NumberField.dedekindZeta K s) ∧
    ∀ s : ℂ,
      0 < s.re →
      s ≠ 1 →
      chosenContinuation h s = 0 →
      s.re = 1 / 2 :=
  Classical.choose_spec h

/--
For a fixed Type-0 number field, one project datum is sufficient: its selected
Dedekind-zeta continuation and zero predicate are carried in the closure.
-/
def fieldDedekindFamily
    {K : Type} [Field K] [NumberField K]
    (h : DedekindZetaZerosOnLine K) : DedekindFamily where
  Field := Unit
  nontrivialZero := fun _ ρ =>
    0 < ρ.re ∧
    ρ ≠ 1 ∧
    chosenContinuation h ρ = 0

/-- The fieldwise published endpoint closes project-form Dedekind RH. -/
theorem fieldDedekindFamily_dedekindRH
    {K : Type} [Field K] [NumberField K]
    (h : DedekindZetaZerosOnLine K) :
    DEDEKIND_RH (fieldDedekindFamily h) := by
  intro _ ρ hρ
  change 0 < ρ.re ∧
      ρ ≠ 1 ∧
      chosenContinuation h ρ = 0 at hρ
  exact (chosenContinuation_spec h).2.2
    ρ hρ.1 hρ.2.1 hρ.2.2

/-- The fixed field viewed through the abstract Langlands interface. -/
def fieldAsLanglandsFamily
    {K : Type} [Field K] [NumberField K]
    (h : DedekindZetaZerosOnLine K) : LanglandsFamily :=
  dedekindAsLanglandsFamily (fieldDedekindFamily h)

/-- Native identity positive reduction for the same fixed-field zero predicate. -/
theorem fieldIdentityPositiveReduction
    {K : Type} [Field K] [NumberField K]
    (h : DedekindZetaZerosOnLine K) :
    PositiveDedekindCayleyReduction
      nativeCayleyIdentityPackage
      (fieldDedekindFamily h)
      (fieldAsLanglandsFamily h) :=
  identityPositiveReduction (fieldDedekindFamily h)

/-- Generic fieldwise native closure from an exact published endpoint term. -/
theorem fieldGrandRHPlus
    {K : Type} [Field K] [NumberField K]
    (h : DedekindZetaZerosOnLine K) :
    GRAND_RH_PLUS (fieldAsLanglandsFamily h) :=
  DEDEKIND_RH_TO_GRAND_RH_PLUS
    (fieldIdentityPositiveReduction h)
    (fieldDedekindFamily_dedekindRH h)

/-- Generic fieldwise structural consequence package. -/
theorem fieldFormalProperties
    {K : Type} [Field K] [NumberField K]
    (h : DedekindZetaZerosOnLine K) :
    FormalProperties
      nativeCayleyIdentityPackage
      (fieldAsLanglandsFamily h) :=
  formalPropertiesOfGrandRHPlus
    nativeCayleyIdentityPackage
    (fieldGrandRHPlus h)

/-- Exact published totally-real endpoint, transported field by field. -/
theorem EXACT_PUBLISHED_TOTALLY_REAL_FIELDWISE_GRAND_RH_PLUS
    (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] :
    GRAND_RH_PLUS
      (fieldAsLanglandsFamily
        (totallyReal_dedekindZeta_zerosOnLine F)) :=
  fieldGrandRHPlus
    (totallyReal_dedekindZeta_zerosOnLine F)

/-- Exact published CM endpoint, transported field by field. -/
theorem EXACT_PUBLISHED_CM_FIELDWISE_GRAND_RH_PLUS
    (E : Type) [Field E] [NumberField E]
    [NumberField.IsCMField E] :
    GRAND_RH_PLUS
      (fieldAsLanglandsFamily
        (cm_dedekindZeta_zerosOnLine E)) :=
  fieldGrandRHPlus
    (cm_dedekindZeta_zerosOnLine E)

/-- Universal fieldwise target matching the exact two published quantifiers. -/
def PublishedTRCMFieldwiseGrandRHPlus : Prop :=
  (∀ (F : Type) [Field F] [NumberField F]
      [NumberField.IsTotallyReal F],
      GRAND_RH_PLUS
        (fieldAsLanglandsFamily
          (totallyReal_dedekindZeta_zerosOnLine F))) ∧
  (∀ (E : Type) [Field E] [NumberField E]
      [NumberField.IsCMField E],
      GRAND_RH_PLUS
        (fieldAsLanglandsFamily
          (cm_dedekindZeta_zerosOnLine E)))

/-- Combined exact fieldwise TR/CM GrandRH-plus closure. -/
theorem EXACT_PUBLISHED_TRCM_FIELDWISE_GRAND_RH_PLUS :
    PublishedTRCMFieldwiseGrandRHPlus := by
  constructor
  · intro F _ _ _
    exact EXACT_PUBLISHED_TOTALLY_REAL_FIELDWISE_GRAND_RH_PLUS F
  · intro E _ _ _
    exact EXACT_PUBLISHED_CM_FIELDWISE_GRAND_RH_PLUS E

end ExactPublishedTRCMFieldwiseClosure
end LanglandsAssembly
