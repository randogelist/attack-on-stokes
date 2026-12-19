import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Trace
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Scope
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXImage

/-!
# WX-03 / WX-I03 PreLean checks

Exercise the trivial sector, ramified primes and both selected roots.
MixedSupply is the outstanding arithmetic input in both applications.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHAxiomTransport
open LanglandsAssembly.GrandRHNativeCircle LanglandsAssembly.GrandRHNativeAnalyticClosure

/-- Literal singleton cases require no choice of powers or classes. -/
theorem trivial_cyclic : ResidualCyclicPowers trivialHeckeSector := by
  intro L h
  exact (h ⟨L, fun _ _ => rfl⟩).elim

/-- In a totally ramified extension only the trivial power survives. -/
theorem totally_ramified {m : ℕ} (hm : 0 < m) (ζ T : ℂ) :
    (∏ j ∈ Finset.range m, powerFactor m ζ T j) = (1 - T)⁻¹ := by
  simpa using unramified_product hm ζ T 1

variable {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}

/-- Retained R_READOUT. Supply h3 at the original seven-input root. -/
theorem selected_root_with_wx03
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (supply : MixedSupply selectedFamilies.finiteHecke)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root h1 h2 (mixedProduct supply) h4 h5 h6 h7

/-- Active R_IMAGE. Use the same product for DownwardProviders.classField. -/
theorem selected_images_with_wxi03
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (supply : MixedSupply selectedFamilies.finiteHecke)
    (G : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (M : ∀ m, ReflectLeft (selectedFamilies.motivic.marked.nontrivialZero m))
    {S T : AutomorphicData} {I : Set S.Datum} {J : Set T.Datum}
    (gmatch : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (mmatch : ∀ m, RightImage (selectedFamilies.motivic.marked.nontrivialZero m) T J)
    (gp : PrimeCayleyContinuationInputs S) (mp : PrimeCayleyContinuationInputs T)
    {r q : ℕ → ℝ} (hr : CofinalRadii r) (hq : CofinalRadii q)
    (ge : ∀ d ∈ I, RadiusBounds r (finitePrimeLaguerre S d))
    (me : ∀ d ∈ J, RadiusBounds q (finitePrimeLaguerre T d)) :
    UNIVERSAL_RH selectedUniversal :=
  selected_urh_of_images ⟨h1, h2, mixedProduct supply⟩ G M gmatch mmatch gp mp hr hq ge me

#check CyclicPrime
#check CyclicSystem.Realized
#check CyclicAt
#check ResidualCyclicPowers
#check TraceList
#check TraceAt
#check MixedSupply
#check selectedProduct
#check selectedDownward
#check mixedProduct
#check selected_b_tier_root
#check selected_urh_of_images

#print axioms period_product
#print axioms unramified_product
#print axioms CyclicPrime.product
#print axioms euler_at
#print axioms CyclicSystem.literal
#print axioms StripMatch.eq
#print axioms CyclicAt.literalList
#print axioms selectedProduct_value
#print axioms selected_zero_cover
#print axioms EulerLog.coeff_eq
#print axioms correction_cases
#print axioms TraceList.trace_eq
#print axioms TraceList.right_iff
#print axioms TraceList.continuation_iff
#print axioms TraceAt.literalList
#print axioms ResidualCyclicPowers.mixed
#print axioms residual_of_mixed
#print axioms mixedProduct_value
#print axioms mixed_zero_cover
#print axioms extension_zero
#print axioms no_accumulation
#print axioms Scope.sine_no_product
#print axioms Scope.no_product_with_same_covers
#print axioms trivial_cyclic
#print axioms totally_ramified
#print axioms selected_root_with_wx03
#print axioms selected_images_with_wxi03

end Secondgen.Admission.OddURH.WX03

end
