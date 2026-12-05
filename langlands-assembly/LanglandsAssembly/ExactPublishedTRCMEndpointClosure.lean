import LanglandsAssembly.NativeTRCMForwardClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace ExactPublishedTRCMEndpointClosure

open PublishedTRCMDedekindAdapter
open NativeTRCMForwardClosure
open SoftATierGrandRHClosure

/-!
# Exact published TR/CM endpoint input and native forward closure

This module replaces the generic project-side `publishedEndpointPackage` axiom
by the exact two theorem statements published at
`liubaiying101/extended-riemann-hypothesis-totally-real-CM`, pinned in the
project discussion to commit `3f71ab605565308bf9434b48fa0ca38173072cf0`:

* `totallyReal_dedekindZeta_zerosOnLine`;
* `cm_dedekindZeta_zerosOnLine`.

The theorem statements below are copied literally at the proposition level.
Their inhabitants are visible external endpoint axioms because the published
project currently uses a different Lean/Mathlib pin.  All conversion into the
project's `DedekindFamily`, the native Cayley package, the identity positive
reduction, and the final GrandRH-plus transport are proved in this package.

The scope remains the exact totally-real/CM Dedekind family re-encoded through
`LanglandsFamily`; no larger automorphic family is asserted.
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

/-- Canonical continuation selected from a published fieldwise endpoint. -/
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

/-- Bundled totally-real number-field datum. -/
structure TotallyRealDatum where
  K : Type
  [fieldInst : Field K]
  [numberFieldInst : NumberField K]
  [totallyRealInst : NumberField.IsTotallyReal K]

/-- Bundled CM number-field datum. -/
structure CMDatum where
  K : Type
  [fieldInst : Field K]
  [numberFieldInst : NumberField K]
  [cmInst : NumberField.IsCMField K]

/-- Project Dedekind family selected canonically from the exact totally-real endpoint. -/
def totallyRealFamily
    (hTR : TotallyRealDedekindZetaZerosOnLine) : DedekindFamily where
  Field := TotallyRealDatum
  nontrivialZero := fun D ρ =>
    letI : Field D.K := D.fieldInst
    letI : NumberField D.K := D.numberFieldInst
    letI : NumberField.IsTotallyReal D.K := D.totallyRealInst
    0 < ρ.re ∧
      ρ ≠ 1 ∧
      chosenContinuation (hTR D.K) ρ = 0

/-- Project Dedekind family selected canonically from the exact CM endpoint. -/
def cmFamily
    (hCM : CMDedekindZetaZerosOnLine) : DedekindFamily where
  Field := CMDatum
  nontrivialZero := fun D ρ =>
    letI : Field D.K := D.fieldInst
    letI : NumberField D.K := D.numberFieldInst
    letI : NumberField.IsCMField D.K := D.cmInst
    0 < ρ.re ∧
      ρ ≠ 1 ∧
      chosenContinuation (hCM D.K) ρ = 0

/-- The exact totally-real endpoint closes project-form Dedekind RH. -/
theorem totallyRealFamily_dedekindRH
    (hTR : TotallyRealDedekindZetaZerosOnLine) :
    DEDEKIND_RH (totallyRealFamily hTR) := by
  intro D ρ hρ
  letI : Field D.K := D.fieldInst
  letI : NumberField D.K := D.numberFieldInst
  letI : NumberField.IsTotallyReal D.K := D.totallyRealInst
  change 0 < ρ.re ∧
      ρ ≠ 1 ∧
      chosenContinuation (hTR D.K) ρ = 0 at hρ
  exact (chosenContinuation_spec (hTR D.K)).2.2
    ρ hρ.1 hρ.2.1 hρ.2.2

/-- The exact CM endpoint closes project-form Dedekind RH. -/
theorem cmFamily_dedekindRH
    (hCM : CMDedekindZetaZerosOnLine) :
    DEDEKIND_RH (cmFamily hCM) := by
  intro D ρ hρ
  letI : Field D.K := D.fieldInst
  letI : NumberField D.K := D.numberFieldInst
  letI : NumberField.IsCMField D.K := D.cmInst
  change 0 < ρ.re ∧
      ρ ≠ 1 ∧
      chosenContinuation (hCM D.K) ρ = 0 at hρ
  exact (chosenContinuation_spec (hCM D.K)).2.2
    ρ hρ.1 hρ.2.1 hρ.2.2

/-- Convert the two exact published endpoint terms into the existing union package. -/
def publishedEndpointPackageOfExactEndpoints
    (hTR : TotallyRealDedekindZetaZerosOnLine)
    (hCM : CMDedekindZetaZerosOnLine) :
    PublishedEndpointPackage where
  totallyRealFamily := totallyRealFamily hTR
  cmFamily := cmFamily hCM
  totallyReal_dedekindZeta_zerosOnLine :=
    totallyRealFamily_dedekindRH hTR
  cm_dedekindZeta_zerosOnLine :=
    cmFamily_dedekindRH hCM

/-- Exact published endpoint package; no generic endpoint-package axiom is used. -/
def exactPublishedEndpointPackage : PublishedEndpointPackage :=
  publishedEndpointPackageOfExactEndpoints
    totallyReal_dedekindZeta_zerosOnLine
    cm_dedekindZeta_zerosOnLine

/-- Exact TR/CM Dedekind union generated by the two published theorem statements. -/
abbrev exactPublishedTRCMDedekindFamily : DedekindFamily :=
  trcmFamily exactPublishedEndpointPackage

/-- The same exact union viewed through the abstract Langlands interface. -/
abbrev exactPublishedTRCMAsLanglandsFamily : LanglandsFamily :=
  dedekindAsLanglandsFamily exactPublishedTRCMDedekindFamily

/-- Native identity positive reduction on the exact published zero family. -/
def exactPublishedTRCMIdentityPositiveReduction :
    PositiveDedekindCayleyReduction
      nativeCayleyIdentityPackage
      exactPublishedTRCMDedekindFamily
      exactPublishedTRCMAsLanglandsFamily :=
  identityPositiveReduction exactPublishedTRCMDedekindFamily

/-- The exact two published endpoints supply RH for their canonical union. -/
theorem EXACT_PUBLISHED_TRCM_DEDEKIND_RH :
    DEDEKIND_RH exactPublishedTRCMDedekindFamily :=
  trcmFamily_dedekindRH exactPublishedEndpointPackage

/--
Native GrandRH-plus closure whose only custom inputs are the exact two published
endpoint theorem statements.
-/
theorem EXACT_PUBLISHED_ENDPOINTS_NATIVE_TRCM_GRAND_RH_PLUS :
    GRAND_RH_PLUS exactPublishedTRCMAsLanglandsFamily :=
  DEDEKIND_RH_TO_GRAND_RH_PLUS
    exactPublishedTRCMIdentityPositiveReduction
    EXACT_PUBLISHED_TRCM_DEDEKIND_RH

/-- Complete family-level consequence package at the same exact scope. -/
theorem EXACT_PUBLISHED_ENDPOINTS_NATIVE_TRCM_FORMAL_PROPERTIES :
    FormalProperties
      nativeCayleyIdentityPackage
      exactPublishedTRCMAsLanglandsFamily :=
  formalPropertiesOfGrandRHPlus
    nativeCayleyIdentityPackage
    EXACT_PUBLISHED_ENDPOINTS_NATIVE_TRCM_GRAND_RH_PLUS

end ExactPublishedTRCMEndpointClosure
end LanglandsAssembly
