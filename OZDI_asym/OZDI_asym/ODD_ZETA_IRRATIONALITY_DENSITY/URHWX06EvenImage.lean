import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Even

/-!
# WX-I06. Revision 8 §65.2, the even-reading consequences

This argument keeps the original germ for the same complex centered
sequence. It yields the energy estimate directly.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open scoped Topology
open TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.AHVRPNTSharpCutoff

variable {S : AutomorphicData} {I : Set S.Datum} {P : PrimeCayleyContinuationInputs S}

def EvenTest (E : ℕ → ℂ) : Prop := Small (evenReading E)

def EvenSpan (E : ℕ → ℂ) : Prop := CharacterSpan (evenReading E)

theorem ResidualProbes.of_even_span (cx : AHVRPNT_UNCONDITIONAL)
    (h : ResidualProbes P I EvenSpan) : ResidualProbes P I EvenTest := by
  intro d hd
  obtain ⟨M, h0, h1, hm, ht⟩ := h d hd
  exact ⟨M, h0, h1, hm, CharacterSpan.small ht cx⟩

theorem ResidualProbes.even_estimate (h : ResidualProbes P I EvenTest) :
    ImageEstimate S I := by
  intro d hd
  obtain ⟨M, h0, _, hm, ht⟩ := h d hd
  have hz : centeredPrime S d M 0 = 0 := by
    have empty : Finset.Icc 2 (0 : ℕ) = ∅ := Finset.Icc_eq_empty_of_lt (by norm_num)
    simp [centeredPrime, empty, h0]
  exact (sparseEnergy_iff_disk_nonzero P d).mpr
    (hm.nonzero_of_even (even_halfBound hz ht)
      (P.continuation.analytic d) (P.continuation.centerNonzero d))

def GrandImage.of_even (P : PrimeCayleyContinuationInputs S)
    (image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (h : ResidualProbes P I EvenTest) : GrandImage where
  model := S
  indices := I
  image := image
  inputs := P
  bounds := (imageEstimate_iff_radiusBounds S I).mp h.even_estimate

end Secondgen.Admission.OddURH.WX06

end
