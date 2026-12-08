import MasterPackage.AffineDyadicAbundance_uncompiled
import MasterPackage.CofinalPositiveCorrelation_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.AffineRelativeWindowEdges

open ChallengerDefinitions ArithmeticSpecialisations
open AffinePrimePowerStrippingV31 AffinePrimePowerNativeBoundV32
open AffineDyadicAbundance_uncompiled CofinalPositiveCorrelation

/-!
SOURCE ONLY — UNCOMPILED.
Two distinct quantitative edges:
* A merely cofinal positive correlation margin gives cofinally many
  cutoffs with the expected-order lower bound on actual prime-pattern counts,
  even after removing any fixed finite prefix.
* A full positive correlation limit gives the same order of lower bound
  in every sufficiently late relative window (X,Y], provided
  Y-X >= eta*Y, where eta > 0 is fixed.
There is no claim about shrinking relative windows or moving affine systems.
-/

/-- A cofinal positive correlation gives linear prime-only mass on cofinal
cutoffs, after discarding any fixed initial segment. -/
theorem COFINAL_POSITIVE_CORRELATION_TO_TAIL_MASS
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (h : CofinalPositiveCorrelation S) :
    ∃ c : ℝ, 0 < c ∧ ∀ A R : ℕ, ∃ X : ℕ,
      max A R ≤ X ∧
        c * (X : ℝ) ≤ affinePrimePatternMass S (A + 1) X := by
  obtain ⟨c, hc, hco⟩ := h
  refine ⟨c / 4, by linarith, ?_⟩
  intro A R
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp
    (NATIVE_AFFINE_CONTAMINATION_VANISHES S hSlopes))
      (c / 2) (by linarith)
  obtain ⟨M, hM⟩ := exists_nat_gt
    (4 * affinePrimePatternMass S 1 A / c)
  obtain ⟨X, hX, hLower⟩ := hco (max (max A R) (max K (M+1)))
  have hAR : max A R ≤ X := (le_max_left _ _).trans hX
  have hAX : A ≤ X := (le_max_left _ _).trans hAR
  have hRest : max K (M+1) ≤ X := (le_max_right _ _).trans hX
  have hKX : K ≤ X := (le_max_left _ _).trans hRest
  have hMX : M+1 ≤ X := (le_max_right _ _).trans hRest
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hCont : affinePrimePowerContamination S 1 X / (X : ℝ) < c / 2 := by
    have hh := hK X hKX
    rw [Real.dist_eq, sub_zero] at hh
    exact (le_abs_self _).trans_lt hh
  have hsplit : S.weightedCorrelation X / (X : ℝ) =
      affinePrimePatternMass S 1 X / (X : ℝ) +
      affinePrimePowerContamination S 1 X / (X : ℝ) := by
    change affineTailWeightedMass S 1 X / (X : ℝ) = _
    rw [affineTailWeightedMass_decomposition, add_div]
  have hP : c / 2 ≤ affinePrimePatternMass S 1 X / (X : ℝ) := by
    linarith
  have hPm := (le_div_iff₀ hx).mp hP
  have hM' : 4 * affinePrimePatternMass S 1 A / c < (X : ℝ) :=
    hM.trans_le (by exact_mod_cast (show M ≤ X by omega))
  have hOld := (div_lt_iff₀ hc).mp hM'
  have hTail := primePatternMass_split S A X hAX
  exact ⟨X, hAR, by nlinarith only [hPm, hOld, hTail]⟩

/-- This count bound is cofinal, not asserted on every dyadic interval.
The lower bound holds beyond any prescribed initial exclusion cutoff A. -/
theorem COFINAL_POSITIVE_CORRELATION_TO_TAIL_ABUNDANCE
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (h : CofinalPositiveCorrelation S) :
    ∃ c : ℝ, 0 < c ∧ ∀ A R : ℕ, ∃ X : ℕ,
      max A R ≤ X ∧ 2 ≤ X ∧
        (c * (X : ℝ)) / ((2 * Real.log (X : ℝ)) ^ S.forms.card) ≤
          (affineTailPrimePatternCount S (A+1) X : ℝ) := by
  obtain ⟨c, hc, hMass⟩ :=
    COFINAL_POSITIVE_CORRELATION_TO_TAIL_MASS S hSlopes h
  refine ⟨c, hc, ?_⟩
  intro A R
  let M := max 2 (3 * affineEnvelopeCoefficient S)
  obtain ⟨X, hX, hPX⟩ := hMass A (max R M)
  have hAX : A ≤ X := (le_max_left _ _).trans hX
  have hRX : max R M ≤ X := (le_max_right _ _).trans hX
  have hMX : M ≤ X := (le_max_right _ _).trans hRX
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hMX
  have hXA : 3 * affineEnvelopeCoefficient S ≤ X :=
    (le_max_right _ _).trans hMX
  have hB : 0 < 2 * Real.log (X : ℝ) := by
    have hl := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    linarith
  have hcBound := primePatternMass_le_count_mul_pow S (A+1) X
    (2 * Real.log (X : ℝ)) hB.le (by
      intro n hn hp L hL
      exact dyadic_prime_factor_le_two_log S X n hXA hX2
        ((Finset.mem_Icc.mp hn).2.trans (by omega)) hp L hL)
  refine ⟨X, max_le hAX ((le_max_left R M).trans hRX), hX2, ?_⟩
  exact (div_le_iff₀ (pow_pos hB _)).mpr (hPX.trans hcBound)

/-- Relative-window mass from endpoint convergence alone. Uniformity here
is over X,Y for fixed S, sigma and eta, not over the family of systems. -/
theorem AFFINE_CORRELATION_TO_RELATIVE_WINDOW_MASS
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (hCorr : Tendsto (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 σ)) :
    ∃ K : ℕ, ∀ X Y : ℕ, K ≤ X → X ≤ Y →
      η * (Y : ℝ) ≤ (Y : ℝ) - (X : ℝ) →
      σ / 2 * ((Y : ℝ) - (X : ℝ)) ≤
        affinePrimePatternMass S (X+1) Y := by
  let δ : ℝ := σ * η / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp
    (primePatternMass_normalized_limit S hSlopes hCorr)) δ hδ
  refine ⟨max K 1, ?_⟩
  intro X Y hX hXY hRel
  have hKX : K ≤ X := (le_max_left _ _).trans hX
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hy : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hxy : (X : ℝ) ≤ Y := by exact_mod_cast hXY
  have hdX := hK X hKX
  have hdY := hK Y (hKX.trans hXY)
  rw [Real.dist_eq] at hdX hdY
  have hu : affinePrimePatternMass S 1 X / (X : ℝ) < σ + δ := by
    linarith [(abs_lt.mp hdX).2]
  have hl : σ - δ < affinePrimePatternMass S 1 Y / (Y : ℝ) := by
    linarith [(abs_lt.mp hdY).1]
  have hu' := (div_lt_iff₀ hx).mp hu
  have hl' := (lt_div_iff₀ hy).mp hl
  have hErr : δ * (X : ℝ) ≤ δ * (Y : ℝ) :=
    mul_le_mul_of_nonneg_left hxy hδ.le
  have hScaled := mul_le_mul_of_nonneg_left hRel (show 0 ≤ σ / 2 by positivity)
  have hSplit := primePatternMass_split S X Y hXY
  dsimp [δ] at hu' hl' hErr
  nlinarith only [hu', hl', hErr, hScaled, hSplit]

theorem AFFINE_CORRELATION_TO_RELATIVE_WINDOW_ABUNDANCE
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (hCorr : Tendsto (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 σ)) :
    ∃ K : ℕ, ∀ X Y : ℕ, K ≤ X → X ≤ Y →
      η * (Y : ℝ) ≤ (Y : ℝ) - (X : ℝ) →
      (σ / 2 * ((Y : ℝ) - (X : ℝ))) /
        ((2 * Real.log (Y : ℝ)) ^ S.forms.card) ≤
          (affineTailPrimePatternCount S (X+1) Y : ℝ) := by
  obtain ⟨K, hK⟩ := AFFINE_CORRELATION_TO_RELATIVE_WINDOW_MASS S hSlopes
    hσ hη hCorr
  let M := max 2 (3 * affineEnvelopeCoefficient S)
  refine ⟨max K M, ?_⟩
  intro X Y hX hXY hRel
  have hMY : M ≤ Y := ((le_max_right _ _).trans hX).trans hXY
  have hY2 : 2 ≤ Y := (le_max_left _ _).trans hMY
  have hYA : 3 * affineEnvelopeCoefficient S ≤ Y :=
    (le_max_right _ _).trans hMY
  have hB : 0 < 2 * Real.log (Y : ℝ) := by
    have hl := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
    linarith
  have hcBound := primePatternMass_le_count_mul_pow S (X+1) Y
    (2 * Real.log (Y : ℝ)) hB.le (by
      intro n hn hp L hL
      exact dyadic_prime_factor_le_two_log S Y n hYA hY2
        ((Finset.mem_Icc.mp hn).2.trans (by omega)) hp L hL)
  exact (div_le_iff₀ (pow_pos hB _)).mpr
    ((hK X Y ((le_max_left _ _).trans hX) hXY hRel).trans hcBound)

#print axioms COFINAL_POSITIVE_CORRELATION_TO_TAIL_MASS
#print axioms COFINAL_POSITIVE_CORRELATION_TO_TAIL_ABUNDANCE
#print axioms AFFINE_CORRELATION_TO_RELATIVE_WINDOW_MASS
#print axioms AFFINE_CORRELATION_TO_RELATIVE_WINDOW_ABUNDANCE

end MasterPackage.AffineRelativeWindowEdges
