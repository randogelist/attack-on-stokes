import ModifiedNSE.CoefficientCriterion
import SingularClosure.InitialCutoffBounds

/-! Removing a fixed low-frequency band from the native three-dimensional QFB test. -/

set_option autoImplicit false

namespace ModifiedNSE.HighModes
noncomputable section
open SingularClosure MethbokeAddon.WeakFouriermanB
open scoped BigOperators ENNReal

/-- Retained modes of squared angular frequency at most R. -/
def lowModes (R : ℝ) (N : ℕ) : Finset (Mode 3) :=
  (cutoffModes N).filter (fun k => frequencyWeight k ≤ R)

/-- The complementary finite sum at the very same Galerkin cutoff. -/
def highModes (R : ℝ) (N : ℕ) : Finset (Mode 3) :=
  (cutoffModes N).filter (fun k => R < frequencyWeight k)

theorem split_charge (R : ℝ) (N : ℕ) (v : Coeff 3) :
    spectralSquare (lowModes R N) v + spectralSquare (highModes R N) v =
      spectralSquare (cutoffModes N) v := by
  simpa only [lowModes, highModes, spectralSquare, not_le] using
    (Finset.sum_filter_add_sum_filter_not (cutoffModes N)
      (fun k => frequencyWeight k ≤ R)
      (fun k => ∑ i : Fin 3, frequencyWeight k * Complex.normSq (v k i)))

/-- Every forward Galerkin slice obeys the same bound on its low modes.
Here R is a threshold for the squared angular frequency. -/
theorem low_charge_le (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a)
    (R : ℝ) (hR : 0 ≤ R) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    spectralSquare (lowModes R N) (canonicalCoefficients ν hν a ha N t) ≤
      R * physicalEnergy a := by
  let g := canonicalGalerkinSolution ν hν a ha N
  have hE : coefficientEnergy N (g.coeff t) ≤ physicalEnergy a := calc
    _ ≤ coefficientEnergy N (g.coeff 0) := g.coefficientEnergy_le_initial hν.le ht
    _ = coefficientEnergy N (datumFourierCoeff a) := g.coefficientEnergy_initial_eq
    _ ≤ physicalEnergy a := coefficientEnergy_initial_cutoff_le N a ha.smooth.continuous
  let mass := fun k : Mode 3 => ∑ i : Fin 3, Complex.normSq (g.coeff t k i)
  have hm (k : Mode 3) : 0 ≤ mass k :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hsub : lowModes R N ⊆ cutoffModes N := Finset.filter_subset _ _
  calc
    spectralSquare (lowModes R N) (canonicalCoefficients ν hν a ha N t) =
        ∑ k ∈ lowModes R N, frequencyWeight k * mass k := by
          simp only [spectralSquare, mass, g, canonicalCoefficients, Finset.mul_sum]
    _ ≤ ∑ k ∈ lowModes R N, R * mass k := Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hk).2 (hm k)
    _ = R * ∑ k ∈ lowModes R N, mass k := by rw [Finset.mul_sum]
    _ ≤ R * coefficientEnergy N (g.coeff t) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hm k)) hR
    _ ≤ R * physicalEnergy a := mul_le_mul_of_nonneg_left hE hR

/-- On any time window a common bound along cofinally many cutoffs is equivalent
to the same test on just the high-frequency part. The cutoff subsequence is preserved. -/
theorem boundedOn_iff_high (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a)
    (R : ℝ) (hR : 0 ≤ R) (H : ℝ) :
    CoefficientCriterion.BoundedOn cutoffModes (canonicalCoefficients ν hν a ha) H ↔
      CoefficientCriterion.BoundedOn (highModes R) (canonicalCoefficients ν hν a ha) H := by
  rw [CoefficientCriterion.boundedOn_iff, CoefficientCriterion.boundedOn_iff]
  let c := canonicalCoefficients ν hν a ha
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K, fun n => ?_⟩
    obtain ⟨N, hn, hb⟩ := hK n
    refine ⟨N, hn, fun t ht htH => ?_⟩
    have hs := split_charge R N (c N t)
    have hl := spectralSquare_nonneg (lowModes R N) (c N t)
    change spectralSquare (highModes R N) (c N t) ≤ K
    linarith only [hs, hl, show spectralSquare (cutoffModes N) (c N t) ≤ K from hb t ht htH]
  · rintro ⟨K, hK⟩
    refine ⟨R * physicalEnergy a + K, fun n => ?_⟩
    obtain ⟨N, hn, hb⟩ := hK n
    refine ⟨N, hn, fun t ht htH => ?_⟩
    change spectralSquare (cutoffModes N) (c N t) ≤ R * physicalEnergy a + K
    rw [← split_charge R N (c N t)]
    exact add_le_add (low_charge_le ν hν a ha R hR N ht) (hb t ht htH)

/-- The single native QFB horizon and the smooth-window approximation input are
the same as in the full coefficient criterion. -/
theorem regular3_iff_high (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a)
    (u : Velocity) (p : Pressure) (τ : ℝ≥0∞) (front : MaximalClassicalFront ν a u p τ)
    (approximation : SmoothWindowApproximation ν hν a ha u τ) (R : ℝ) (hR : 0 ≤ R) :
    Native.Regular3 ν a ↔
      CoefficientCriterion.BoundedOn (highModes R) (canonicalCoefficients ν hν a ha)
        (QuasiFeffermanB.cutoff (criticalL2Representative a) ν) :=
  (CoefficientCriterion.regular3_iff_bounded_coefficients ν hν a ha u p τ front approximation).trans
    (boundedOn_iff_high ν hν a ha R hR _)

/-- Failure forces an excursion above each proposed budget at every sufficiently
large cutoff. The time witnessing the excursion may depend on the cutoff. -/
theorem high_excursions_of_not_regular (ν : ℝ) (hν : 0 < ν) (a : Field)
    (ha : SmoothSigmaZero a) (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (front : MaximalClassicalFront ν a u p τ)
    (approximation : SmoothWindowApproximation ν hν a ha u τ)
    (h : ¬ Native.Regular3 ν a) (R : ℝ) (hR : 0 ≤ R) (B : ℝ) :
    ∃ n : ℕ, ∀ N : ℕ, n ≤ N → ∃ t : ℝ, 0 ≤ t ∧
      t ≤ QuasiFeffermanB.cutoff (criticalL2Representative a) ν ∧
      B < spectralSquare (highModes R N) (canonicalCoefficients ν hν a ha N t) := by
  classical
  have hbad : ¬ CofinalPeakBound (highModes R) (canonicalCoefficients ν hν a ha)
      (QuasiFeffermanB.cutoff (criticalL2Representative a) ν) :=
    fun hb => h ((regular3_iff_high ν hν a ha u p τ front approximation R hR).mpr
      ((CoefficientCriterion.boundedOn_iff _ _ _).mpr hb))
  by_contra hno
  apply hbad
  refine ⟨B, fun n => ?_⟩
  by_contra hc
  apply hno
  refine ⟨n, fun N hn => ?_⟩
  by_contra hall
  apply hc
  refine ⟨N, hn, fun t ht htH => le_of_not_gt ?_⟩
  exact fun hB => hall ⟨t, ht, htH, hB⟩

end
end ModifiedNSE.HighModes
