import LanglandsAssembly.ExactPublishedTRCMFieldwiseClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ExactPublishedTRCMFieldwiseClosure

/-- The generic fixed-field adapter is callable without a family universe lift. -/
example
    {K : Type} [Field K] [NumberField K]
    (h : DedekindZetaZerosOnLine K) :
    DEDEKIND_RH (fieldDedekindFamily h) :=
  fieldDedekindFamily_dedekindRH h

/-- The generic positive reduction is the native identity reduction. -/
example
    {K : Type} [Field K] [NumberField K]
    (h : DedekindZetaZerosOnLine K) :
    PositiveDedekindCayleyReduction
      NativeTRCMForwardClosure.nativeCayleyIdentityPackage
      (fieldDedekindFamily h)
      (fieldAsLanglandsFamily h) :=
  fieldIdentityPositiveReduction h

/-- Every exact totally-real endpoint instance closes its fieldwise family. -/
example
    (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] :
    GRAND_RH_PLUS
      (fieldAsLanglandsFamily
        (totallyReal_dedekindZeta_zerosOnLine F)) :=
  EXACT_PUBLISHED_TOTALLY_REAL_FIELDWISE_GRAND_RH_PLUS F

/-- Every exact CM endpoint instance closes its fieldwise family. -/
example
    (E : Type) [Field E] [NumberField E]
    [NumberField.IsCMField E] :
    GRAND_RH_PLUS
      (fieldAsLanglandsFamily
        (cm_dedekindZeta_zerosOnLine E)) :=
  EXACT_PUBLISHED_CM_FIELDWISE_GRAND_RH_PLUS E

/-- Both exact published quantifiers are represented in one proposition. -/
example : PublishedTRCMFieldwiseGrandRHPlus :=
  EXACT_PUBLISHED_TRCM_FIELDWISE_GRAND_RH_PLUS

/-
Expected dependency boundary:

* `fieldDedekindFamily_dedekindRH`, `fieldIdentityPositiveReduction`,
  `fieldGrandRHPlus`, and `fieldFormalProperties` use only standard Lean
  foundations when their endpoint proof is supplied as an argument;
* the totally-real specialization adds only
  `totallyReal_dedekindZeta_zerosOnLine`;
* the CM specialization adds only `cm_dedekindZeta_zerosOnLine`;
* the combined theorem adds exactly those two endpoint roots;
* no `publishedEndpointPackage`, Cayley package axiom, positive-reduction
  axiom, selected-family adapter, or monolithic project assembly appears.
-/
#print axioms LanglandsAssembly.ExactPublishedTRCMFieldwiseClosure.chosenContinuation_spec
#print axioms LanglandsAssembly.ExactPublishedTRCMFieldwiseClosure.fieldDedekindFamily_dedekindRH
#print axioms LanglandsAssembly.ExactPublishedTRCMFieldwiseClosure.fieldIdentityPositiveReduction
#print axioms LanglandsAssembly.ExactPublishedTRCMFieldwiseClosure.fieldGrandRHPlus
#print axioms LanglandsAssembly.ExactPublishedTRCMFieldwiseClosure.fieldFormalProperties
#print axioms LanglandsAssembly.ExactPublishedTRCMFieldwiseClosure.EXACT_PUBLISHED_TOTALLY_REAL_FIELDWISE_GRAND_RH_PLUS
#print axioms LanglandsAssembly.ExactPublishedTRCMFieldwiseClosure.EXACT_PUBLISHED_CM_FIELDWISE_GRAND_RH_PLUS
#print axioms LanglandsAssembly.ExactPublishedTRCMFieldwiseClosure.EXACT_PUBLISHED_TRCM_FIELDWISE_GRAND_RH_PLUS

end LanglandsAssembly
