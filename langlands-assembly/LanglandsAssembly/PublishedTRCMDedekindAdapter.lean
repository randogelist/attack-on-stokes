import LanglandsAssembly.SoftATierGrandRHClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace PublishedTRCMDedekindAdapter

open PotentiallyATierableGrandRHClosure
open SoftATierGrandRHClosure

/-!
# Published totally-real/CM Dedekind endpoint adapter

Pinned external source:

* repository: `liubaiying101/extended-riemann-hypothesis-totally-real-CM`;
* commit: `3f71ab605565308bf9434b48fa0ca38173072cf0`;
* endpoints: `totallyReal_dedekindZeta_zerosOnLine` and
  `cm_dedekindZeta_zerosOnLine`.

The external package uses a newer Lean/Mathlib foundation, so this module does
not pretend that a direct import has already been established.  Instead it
records the two published endpoints as one visible project-side axiom package,
then proves all purely formal transport steps natively.

The second visible input, `selectedFamilyToPublishedTRCM`, is the exact endpoint
matching obligation: every datum and zero of the currently selected Dedekind
family must embed into the totally-real/CM union while preserving the zero.
Neither input is an unconditional theorem of this package.
-/

/--
Project-side image of the two published endpoint theorems.  The family objects
are kept explicit so later work can replace this axiom package by a compatible
native import and exact family definitions.
-/
structure PublishedEndpointPackage where
  totallyRealFamily : DedekindFamily
  cmFamily : DedekindFamily
  totallyReal_dedekindZeta_zerosOnLine :
    DEDEKIND_RH totallyRealFamily
  cm_dedekindZeta_zerosOnLine :
    DEDEKIND_RH cmFamily

/-- The two pinned published endpoints, admitted as visible literature inputs. -/
axiom publishedEndpointPackage : PublishedEndpointPackage

/-- Disjoint union of the published totally-real and CM Dedekind families. -/
def trcmFamily (P : PublishedEndpointPackage) : DedekindFamily where
  Field := Sum P.totallyRealFamily.Field P.cmFamily.Field
  nontrivialZero := fun L ρ =>
    match L with
    | Sum.inl K => P.totallyRealFamily.nontrivialZero K ρ
    | Sum.inr K => P.cmFamily.nontrivialZero K ρ

/-- The two published endpoint inhabitants close RH on their disjoint union. -/
theorem trcmFamily_dedekindRH (P : PublishedEndpointPackage) :
    DEDEKIND_RH (trcmFamily P) := by
  intro L ρ hρ
  cases L with
  | inl K =>
      exact P.totallyReal_dedekindZeta_zerosOnLine K ρ hρ
  | inr K =>
      exact P.cm_dedekindZeta_zerosOnLine K ρ hρ

/-- A zero-preserving map from one abstract Dedekind family into another. -/
structure ZeroPreservingEmbedding
    (source target : DedekindFamily) where
  embed : source.Field → target.Field
  zero_preserving :
    ∀ L : source.Field, ∀ ρ : ℂ,
      source.nontrivialZero L ρ →
        target.nontrivialZero (embed L) ρ

/-- Dedekind RH transports contravariantly along a zero-preserving embedding. -/
theorem dedekindRH_of_zeroPreservingEmbedding
    {source target : DedekindFamily}
    (E : ZeroPreservingEmbedding source target)
    (hTarget : DEDEKIND_RH target) :
    DEDEKIND_RH source := by
  intro L ρ hρ
  exact hTarget (E.embed L) ρ (E.zero_preserving L ρ hρ)

/--
Exact current matching obligation.  Replacing this axiom by a construction
means that the current selected Dedekind family has been identified with a
zero-preserving subfamily of the published totally-real/CM union.
-/
axiom selectedFamilyToPublishedTRCM :
  ZeroPreservingEmbedding
    selectedDedekindFamily
    (trcmFamily publishedEndpointPackage)

/-- Generic endpoint adapter, independent of the selected project family. -/
theorem publishedEndpoints_supply
    (P : PublishedEndpointPackage)
    {K : DedekindFamily}
    (E : ZeroPreservingEmbedding K (trcmFamily P)) :
    DEDEKIND_RH K :=
  dedekindRH_of_zeroPreservingEmbedding E (trcmFamily_dedekindRH P)

/-- The published TR/CM endpoint package supplies the current Dedekind input. -/
theorem PUBLISHED_TRCM_SUPPLIES_SELECTED_DEDEKIND_RH :
    DEDEKIND_RH selectedDedekindFamily :=
  publishedEndpoints_supply
    publishedEndpointPackage
    selectedFamilyToPublishedTRCM

/--
Literature-conditional GrandRH-plus capstone.  Its nonstandard assumptions are
kept visible through the endpoint package, the family-matching adapter, and the
existing potentially A-tierable positive-reduction/Cayley packages.
-/
theorem LITERATURE_CONDITIONAL_TRCM_GRAND_RH_PLUS :
    GRAND_RH_PLUS selectedLanglandsFamily :=
  SOFT_A_TIER_GRAND_RH_PLUS_CLOSURE
    PUBLISHED_TRCM_SUPPLIES_SELECTED_DEDEKIND_RH

end PublishedTRCMDedekindAdapter
end LanglandsAssembly
