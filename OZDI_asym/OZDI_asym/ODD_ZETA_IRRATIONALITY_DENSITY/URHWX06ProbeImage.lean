import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Sample
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Reciprocals
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06LogVariation
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Character
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXI06Grand

/-!
# WX-I06. Discharge the radius field from two arithmetic readings

The summatory function and the local identity must use the same model,
datum and continuous subtraction sampled at integers.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open LanglandsAssembly.AHVRPNTSharpCutoff

variable {S : AutomorphicData} {I : Set S.Datum} {P : PrimeCayleyContinuationInputs S}

theorem probeVariation : ProbeVariation :=
  ⟨variation_inverseProbe probeEven_reciprocal, variation_inverseProbe probeOdd_reciprocal⟩

def TwoReadings (E : ℕ → ℂ) : Prop :=
  Small (plusReading E) ∧ Small (minusReading E)

def ResidualProbes (P : PrimeCayleyContinuationInputs S) (I : Set S.Datum)
    (test : (ℕ → ℂ) → Prop) : Prop :=
  ∀ d ∈ residualImage S I, ∃ M : ℕ → ℂ, M 0 = 0 ∧ M 1 = 0 ∧
    MellinMatch (P.continuation.regularized d) (centeredPrime S d M) ∧
    test (centeredPrime S d M)

theorem ResidualProbes.of_center {test : (ℕ → ℂ) → Prop}
    (h : ∀ d ∈ residualImage S I, EulerCenter S d ∧
      ∃ M : ℕ → ℂ, M 0 = 0 ∧ M 1 = 0 ∧ SampleCorrection S d M ∧ test (centeredPrime S d M)) :
    ResidualProbes P I test := by
  intro d hd
  obtain ⟨e, M, h0, h1, corr, ht⟩ := h d hd
  exact ⟨M, h0, h1, mellinMatch_of_center P d e corr, ht⟩

theorem ResidualProbes.of_characters (cx : AHVRPNT_UNCONDITIONAL)
    (h : ResidualProbes P I CharacterPair) : ResidualProbes P I TwoReadings := by
  intro d hd
  obtain ⟨M, h0, h1, hm, pair⟩ := h d hd
  exact ⟨M, h0, h1, hm, pair.readings cx⟩

theorem ResidualProbes.estimate (h : ResidualProbes P I TwoReadings) :
    ImageEstimate S I := by
  intro d hd
  obtain ⟨M, h0, _, hm, hp, hn⟩ := h d hd
  have hz : centeredPrime S d M 0 = 0 := by
    have empty : Finset.Icc 2 (0 : ℕ) = ∅ := by
      ext n
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    simp [centeredPrime, empty, h0]
  exact sparseEnergy_of_squareRootError P d hm (squareRootError_of_readings probeVariation hz hp hn)

def GrandImage.of_probes (P : PrimeCayleyContinuationInputs S) (I : Set S.Datum)
    (image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (h : ResidualProbes P I TwoReadings) : GrandImage where
  model := S
  indices := I
  image := image
  inputs := P
  bounds := (imageEstimate_iff_radiusBounds S I).mp h.estimate

end Secondgen.Admission.OddURH.WX06

end
