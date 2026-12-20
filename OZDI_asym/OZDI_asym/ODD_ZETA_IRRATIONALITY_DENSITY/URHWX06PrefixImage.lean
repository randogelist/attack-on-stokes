import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06PrefixGerm
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Weighted
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06EvenImage

/-!
# WX-I06. One-sided tests on the original residual image

The only arithmetic requirement beyond the common sampled identity
is a bound on negative excursions of the real prefix.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open scoped Topology
open TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.AHVRPNTSharpCutoff

variable {E : ℕ → ℂ} {F : ℂ → ℂ}
variable {S : AutomorphicData} {I : Set S.Datum} {P : PrimeCayleyContinuationInputs S}

theorem MellinMatch.nonzero_of_lower (hm : MellinMatch F E)
    (hl : Lower E) (hf : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (h0 : F 0 ≠ 0) :
    ∀ w : ℂ, ‖w‖ < 1 → F w ≠ 0 :=
  hm.nonzero_of_minus_abscissa hl.minus_abscissa hf h0

theorem lower_centered_iff (S : AutomorphicData) (d : S.Datum) {M : ℕ → ℂ}
    (h0 : M 0 = 0) :
    Lower (centeredPrime S d M) ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
        -(C * (N : ℝ) ^ ((1 : ℝ)/2 + ε)) ≤
          (∑ k ∈ Finset.Ico 2 N, (1 - (k : ℝ) / (N : ℝ)) * (S.vonMangoldt d k).re) -
            (∑ n ∈ Finset.range N, (M n).re) / (N : ℝ) := by
  simp only [Lower, prefixAverage_centered S d h0]

theorem ResidualProbes.lower_of_even (h : ResidualProbes P I EvenTest) :
    ResidualProbes P I Lower := by
  intro d hd
  obtain ⟨M, h0, h1, hm, ht⟩ := h d hd
  have hz : centeredPrime S d M 0 = 0 := by
    have empty : Finset.Icc 2 (0 : ℕ) = ∅ := Finset.Icc_eq_empty_of_lt (by norm_num)
    simp [centeredPrime, empty, h0]
  exact ⟨M, h0, h1, hm, lower_of_halfBound (even_halfBound hz ht)⟩

theorem ResidualProbes.lower_of_span (cx : AHVRPNT_UNCONDITIONAL)
    (h : ResidualProbes P I EvenSpan) : ResidualProbes P I Lower :=
  (ResidualProbes.of_even_span cx h).lower_of_even

theorem ResidualProbes.estimate_of_minus {test : (ℕ → ℂ) → Prop}
    (h : ResidualProbes P I test)
    (bound : ∀ E, test E →
      LSeries.abscissaOfAbsConv (prefixMinus E) ≤ ((5/2 : ℝ) : EReal)) :
    ImageEstimate S I := by
  intro d hd
  obtain ⟨M, _, _, hm, ht⟩ := h d hd
  exact (sparseEnergy_iff_disk_nonzero P d).mpr
    (hm.nonzero_of_minus_abscissa (bound _ ht)
      (P.continuation.analytic d) (P.continuation.centerNonzero d))

/-- The implication (65.2) with the original P, I and centered sequence. -/
theorem ResidualProbes.lower_estimate (h : ResidualProbes P I Lower) :
    ImageEstimate S I :=
  h.estimate_of_minus fun _ hl => hl.minus_abscissa

theorem ResidualProbes.weighted_estimate (h : ResidualProbes P I WeightedLower) :
    ImageEstimate S I :=
  h.estimate_of_minus fun _ hl => hl.minus_abscissa

def GrandImage.of_lower (P : PrimeCayleyContinuationInputs S)
    (image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (h : ResidualProbes P I Lower) : GrandImage where
  model := S
  indices := I
  image := image
  inputs := P
  bounds := (imageEstimate_iff_radiusBounds S I).mp h.lower_estimate

def GrandImage.of_weighted (P : PrimeCayleyContinuationInputs S)
    (image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (h : ResidualProbes P I WeightedLower) : GrandImage where
  model := S
  indices := I
  image := image
  inputs := P
  bounds := (imageEstimate_iff_radiusBounds S I).mp h.weighted_estimate

end Secondgen.Admission.OddURH.WX06

end
