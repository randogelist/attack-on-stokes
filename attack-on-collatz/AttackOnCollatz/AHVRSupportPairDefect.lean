import AttackOnCollatz.AHVRSupportPairEquivalence

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace AttackOnCollatz

/-!
# Exact prime-pair mismatch defect

This module replaces the abstract expression `1 - purity` by the literal
probability that two uniformly sampled prime starts have different actual orbit
minima.  The identity between purity and mismatch is finite and exact at every
cutoff containing the prime `2`.
-/

/-- Indicator that two starts have different actual orbit minima. -/
def differentMinimumIndicator (p q : ℕ) : ℝ :=
  if orbitMinimum p = orbitMinimum q then 0 else 1

/-- The equal-minimum and different-minimum indicators partition one. -/
theorem same_add_differentMinimumIndicator (p q : ℕ) :
    sameMinimumIndicator p q + differentMinimumIndicator p q = 1 := by
  by_cases h : orbitMinimum p = orbitMinimum q <;>
    simp [sameMinimumIndicator, differentMinimumIndicator, h]

/-- Prime-pair mismatch probability at cutoff `X`. -/
def primeMinimumPairDefectAt (X : ℕ) : ℝ :=
  primePairMean X differentMinimumIndicator

/-- Exact finite partition of the ordered-prime-pair law. -/
theorem primeMinimumPairPurity_add_defect_eq_one
    {X : ℕ} (hX : 2 ≤ X) :
    primeMinimumPairPurityAt X + primeMinimumPairDefectAt X = 1 := by
  unfold primeMinimumPairPurityAt primeMinimumPairDefectAt
  rw [← primePairMean_add]
  have hfun :
      (fun p q : ℕ =>
        sameMinimumIndicator p q + differentMinimumIndicator p q) =
      (fun _ _ : ℕ => (1 : ℝ) * 1) := by
    funext p q
    rw [same_add_differentMinimumIndicator]
    norm_num
  rw [hfun, primePairMean_product, primeMean_one hX]
  norm_num

/-- Asymptotic vanishing of the literal pair-mismatch probability. -/
def PrimeMinimumPairDefectZero : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      primeMinimumPairDefectAt X ≤ ε

/-- Pair purity tending to one is exactly pair mismatch tending to zero. -/
theorem primeMinimumPairPurity_iff_defectZero :
    PrimeMinimumPairPurity ↔ PrimeMinimumPairDefectZero := by
  constructor
  · intro hPurity ε hε
    obtain ⟨X₀, hX₀⟩ := hPurity ε hε
    refine ⟨max 2 X₀, ?_⟩
    intro X hX
    have hX2 : 2 ≤ X := (Nat.le_max_left 2 X₀).trans hX
    have hXX₀ : X₀ ≤ X := (Nat.le_max_right 2 X₀).trans hX
    have hLower := hX₀ X hXX₀
    have hPartition := primeMinimumPairPurity_add_defect_eq_one hX2
    linarith
  · intro hDefect ε hε
    obtain ⟨X₀, hX₀⟩ := hDefect ε hε
    refine ⟨max 2 X₀, ?_⟩
    intro X hX
    have hX2 : 2 ≤ X := (Nat.le_max_left 2 X₀).trans hX
    have hXX₀ : X₀ ≤ X := (Nat.le_max_right 2 X₀).trans hX
    have hUpper := hX₀ X hXX₀
    have hPartition := primeMinimumPairPurity_add_defect_eq_one hX2
    linarith

/-- Literal moving-H2 contract phrased directly as control of the pair-mismatch
probability. -/
structure CollatzMaskedMovingPairDefectH2 : Prop where
  defectMajorant : ℕ → ℝ
  majorant_nonneg : ∀ X : ℕ, 0 ≤ defectMajorant X
  majorant_tendsto_zero : Tendsto defectMajorant atTop (𝓝 0)
  pair_defect_le :
    ∀ᶠ X : ℕ in atTop,
      primeMinimumPairDefectAt X ≤ defectMajorant X

/-- The direct pair-defect H2 contract yields pair mismatch zero. -/
theorem primeMinimumPairDefectZero_of_maskedMovingPairDefectH2
    (hH2 : CollatzMaskedMovingPairDefectH2) :
    PrimeMinimumPairDefectZero := by
  intro ε hε
  have hsmall : ∀ᶠ X : ℕ in atTop, hH2.defectMajorant X < ε :=
    hH2.majorant_tendsto_zero.eventually (Iio_mem_nhds hε)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (hH2.pair_defect_le.and hsmall)
  refine ⟨X₀, ?_⟩
  intro X hX
  have hpair := hX₀ X hX
  exact hpair.1.trans hpair.2.le

/-- The direct pair-defect H2 contract yields prime-pair purity. -/
theorem primeMinimumPairPurity_of_maskedMovingPairDefectH2
    (hH2 : CollatzMaskedMovingPairDefectH2) :
    PrimeMinimumPairPurity :=
  primeMinimumPairPurity_iff_defectZero.mpr
    (primeMinimumPairDefectZero_of_maskedMovingPairDefectH2 hH2)

/-- The earlier `1 - purity` majorant and the literal pair-defect majorant are
interconvertible without analytical loss. -/
theorem maskedMovingPairH2_iff_pairDefectH2 :
    CollatzMaskedMovingPairH2 ↔ CollatzMaskedMovingPairDefectH2 := by
  constructor
  · rintro ⟨majorant, hnonneg, htendsto, hbound⟩
    refine
      { defectMajorant := majorant
        majorant_nonneg := hnonneg
        majorant_tendsto_zero := htendsto
        pair_defect_le := ?_ }
    filter_upwards [hbound, eventually_ge_atTop (2 : ℕ)] with X hXbound hX2
    have hPartition := primeMinimumPairPurity_add_defect_eq_one hX2
    linarith
  · intro hDefect
    refine ⟨hDefect.defectMajorant, hDefect.majorant_nonneg,
      hDefect.majorant_tendsto_zero, ?_⟩
    filter_upwards [hDefect.pair_defect_le,
      eventually_ge_atTop (2 : ℕ)] with X hXbound hX2
    have hPartition := primeMinimumPairPurity_add_defect_eq_one hX2
    linarith

/-- Under the two Mazur density gaps and total variation, Collatz is equivalent
to literal vanishing of prime-pair mismatch. -/
theorem orbitMinimumCollatz_iff_primeMinimumPairDefectZero
    (hGood : MazurGoodDensityGap)
    (hBad : MazurBadDensityGap)
    (hTV : TotalVariationBound) :
    OrbitMinimumCollatz ↔ PrimeMinimumPairDefectZero := by
  rw [← primeMinimumPairPurity_iff_defectZero]
  exact orbitMinimumCollatz_iff_primeMinimumPairPurity hGood hBad hTV

/-- AHVRPNT-facing exact pair-defect equivalence. -/
theorem AHVRPNT_ORBIT_MINIMUM_COLLATZ_IFF_PAIR_DEFECT_ZERO
    (hGood : MazurGoodDensityGap)
    (hBad : MazurBadDensityGap)
    (hVariance : FixedWindowVarianceRate) :
    OrbitMinimumCollatz ↔ PrimeMinimumPairDefectZero :=
  orbitMinimumCollatz_iff_primeMinimumPairDefectZero hGood hBad
    (AHVRPNT_COLLATZ_TOTAL_VARIATION_one_input hVariance)

/-- Direct masked moving pair-defect H2 closure. -/
theorem AHVRPNT_MAZUR_COLLATZ_PAIR_DEFECT_H2_CLOSURE
    (hGood : MazurGoodDensityGap)
    (hBad : MazurBadDensityGap)
    (hVariance : FixedWindowVarianceRate)
    (hH2 : CollatzMaskedMovingPairDefectH2) :
    OrbitMinimumCollatz :=
  orbitMinimumCollatz_of_prime_pair_purity hGood hBad
    (AHVRPNT_COLLATZ_TOTAL_VARIATION_one_input hVariance)
    (primeMinimumPairPurity_of_maskedMovingPairDefectH2 hH2)

end AttackOnCollatz
