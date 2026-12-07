import AttackOnCollatz.AHVRSupportAnalytic

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace AttackOnCollatz

/-!
# Prime-pair purity closure for the AHVRPNT / Mazur Collatz spine

This module proves the elementary two-point algebra needed by the masked-H2
route.  A hypothetical counterexample gives a positive bad-prime mass, while
the basin of one gives a positive good-prime mass.  Prime-pair purity is then
bounded uniformly below one.
-/

/-- Indicator of the good orbit-minimum atom. -/
def goodMinimumIndicator (k : ℕ) : ℝ :=
  if k = 1 then 1 else 0

theorem goodMinimumIndicator_bounded :
    BoundedObservable goodMinimumIndicator := by
  intro k
  unfold goodMinimumIndicator
  split <;> norm_num

theorem good_add_bad_indicator (k : ℕ) :
    goodMinimumIndicator k + badMinimumIndicator k = 1 := by
  unfold goodMinimumIndicator badMinimumIndicator
  split <;> norm_num

/-- Integer-start mass of the basin whose actual minimum is one. -/
def integerGoodMass (X : ℕ) : ℝ :=
  integerMean X (fun n => goodMinimumIndicator (orbitMinimum n))

/-- Prime-start mass of the basin whose actual minimum is one. -/
def primeGoodMass (X : ℕ) : ℝ :=
  primeMean X (fun n => goodMinimumIndicator (orbitMinimum n))

/-- Quantitative positive-density input for the basin of one.  This is the
second Mazur-facing provider, separate from the bad-density amplification. -/
def MazurGoodDensityGap : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∃ X₀ : ℕ,
    ∀ X : ℕ, X₀ ≤ X → γ ≤ integerGoodMass X

/-- The prime `2` is present at every cutoff at least two. -/
theorem two_mem_primesUpTo {X : ℕ} (hX : 2 ≤ X) :
    2 ∈ primesUpTo X := by
  apply Finset.mem_filter.mpr
  constructor
  · change 2 ∈ Finset.Icc 1 X
    exact Finset.mem_Icc.mpr ⟨by omega, hX⟩
  · exact Nat.prime_two

/-- Uniform prime averaging preserves the constant one once the prime set is
nonempty. -/
theorem primeMean_one {X : ℕ} (hX : 2 ≤ X) :
    primeMean X (fun _ => (1 : ℝ)) = 1 := by
  have hcardNat : (primesUpTo X).card ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨2, two_mem_primesUpTo hX⟩
  have hcardReal : ((primesUpTo X).card : ℝ) ≠ 0 := by
    exact_mod_cast hcardNat
  unfold primeMean
  simp [hcardReal]

/-- Good and bad prime masses form an exact partition. -/
theorem primeGoodMass_add_primeBadMass {X : ℕ} (hX : 2 ≤ X) :
    primeGoodMass X + primeBadMass X = 1 := by
  unfold primeGoodMass primeBadMass
  rw [← primeMean_add]
  have hfun :
      (fun p : ℕ =>
        goodMinimumIndicator (orbitMinimum p) +
          badMinimumIndicator (orbitMinimum p)) =
      (fun _ : ℕ => (1 : ℝ)) := by
    funext p
    exact good_add_bad_indicator (orbitMinimum p)
  rw [hfun]
  exact primeMean_one hX

/-- Uniform mean over ordered prime pairs. -/
def primePairMean (X : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  (((primesUpTo X).card : ℝ)⁻¹) ^ 2 *
    ∑ p ∈ primesUpTo X, ∑ q ∈ primesUpTo X, f p q

theorem primePairMean_mono (X : ℕ) (f g : ℕ → ℕ → ℝ)
    (h : ∀ p ∈ primesUpTo X, ∀ q ∈ primesUpTo X, f p q ≤ g p q) :
    primePairMean X f ≤ primePairMean X g := by
  unfold primePairMean
  apply mul_le_mul_of_nonneg_left
  · apply Finset.sum_le_sum
    intro p hp
    apply Finset.sum_le_sum
    intro q hq
    exact h p hp q hq
  · positivity

theorem primePairMean_add (X : ℕ) (f g : ℕ → ℕ → ℝ) :
    primePairMean X (fun p q => f p q + g p q) =
      primePairMean X f + primePairMean X g := by
  unfold primePairMean
  have hsum :
      (∑ p ∈ primesUpTo X,
        ∑ q ∈ primesUpTo X, (f p q + g p q)) =
      (∑ p ∈ primesUpTo X, ∑ q ∈ primesUpTo X, f p q) +
      (∑ p ∈ primesUpTo X, ∑ q ∈ primesUpTo X, g p q) := by
    calc
      _ = ∑ p ∈ primesUpTo X,
          ((∑ q ∈ primesUpTo X, f p q) +
            (∑ q ∈ primesUpTo X, g p q)) := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [Finset.sum_add_distrib]
      _ = _ := by rw [Finset.sum_add_distrib]
  rw [hsum]
  ring

theorem primePairMean_product (X : ℕ) (f g : ℕ → ℝ) :
    primePairMean X (fun p q => f p * g q) =
      primeMean X f * primeMean X g := by
  unfold primePairMean primeMean
  have hsum :
      (∑ p ∈ primesUpTo X,
        ∑ q ∈ primesUpTo X, f p * g q) =
      (∑ p ∈ primesUpTo X, f p) *
        (∑ q ∈ primesUpTo X, g q) := by
    calc
      _ = ∑ p ∈ primesUpTo X,
          f p * (∑ q ∈ primesUpTo X, g q) := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [Finset.mul_sum]
      _ = _ := by rw [Finset.sum_mul]
  rw [hsum]
  ring

/-- Indicator that two prime starts have the same actual orbit minimum. -/
def sameMinimumIndicator (p q : ℕ) : ℝ :=
  if orbitMinimum p = orbitMinimum q then 1 else 0

/-- Prime-pair purity in its direct two-point form. -/
def primeMinimumPairPurityAt (X : ℕ) : ℝ :=
  primePairMean X sameMinimumIndicator

/-- Asymptotic concentration of the prime-minimum pair law. -/
def PrimeMinimumPairPurity : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      1 - ε ≤ primeMinimumPairPurityAt X

/-- Equal minima imply that both starts are good or both are bad. -/
theorem sameMinimumIndicator_le_good_bad_split (p q : ℕ) :
    sameMinimumIndicator p q ≤
      goodMinimumIndicator (orbitMinimum p) *
          goodMinimumIndicator (orbitMinimum q) +
        badMinimumIndicator (orbitMinimum p) *
          badMinimumIndicator (orbitMinimum q) := by
  by_cases hp : orbitMinimum p = 1 <;>
    by_cases hq : orbitMinimum q = 1 <;>
      by_cases heq : orbitMinimum p = orbitMinimum q <;>
        simp [sameMinimumIndicator, goodMinimumIndicator,
          badMinimumIndicator, hp, hq, heq]

/-- Pair purity is bounded by the squared good and bad masses. -/
theorem primeMinimumPairPurity_le_good_sq_add_bad_sq (X : ℕ) :
    primeMinimumPairPurityAt X ≤
      (primeGoodMass X) ^ 2 + (primeBadMass X) ^ 2 := by
  calc
    primeMinimumPairPurityAt X =
        primePairMean X sameMinimumIndicator := rfl
    _ ≤ primePairMean X
        (fun p q =>
          goodMinimumIndicator (orbitMinimum p) *
              goodMinimumIndicator (orbitMinimum q) +
            badMinimumIndicator (orbitMinimum p) *
              badMinimumIndicator (orbitMinimum q)) :=
      primePairMean_mono X _ _ (fun p _ q _ =>
        sameMinimumIndicator_le_good_bad_split p q)
    _ = primePairMean X
          (fun p q =>
            goodMinimumIndicator (orbitMinimum p) *
              goodMinimumIndicator (orbitMinimum q)) +
        primePairMean X
          (fun p q =>
            badMinimumIndicator (orbitMinimum p) *
              badMinimumIndicator (orbitMinimum q)) :=
      primePairMean_add X _ _
    _ = _ := by
      rw [primePairMean_product, primePairMean_product]
      simp only [primeGoodMass, primeBadMass, pow_two]

/-- A moving-H2 majorant for the direct prime-pair purity defect. -/
def CollatzMaskedMovingPairH2 : Prop :=
  ∃ defectMajorant : ℕ → ℝ,
    (∀ X : ℕ, 0 ≤ defectMajorant X) ∧
    Tendsto defectMajorant atTop (𝓝 0) ∧
    (∀ᶠ X : ℕ in atTop,
      1 - primeMinimumPairPurityAt X ≤ defectMajorant X)

theorem primeMinimumPairPurity_of_maskedMovingPairH2
    (hH2 : CollatzMaskedMovingPairH2) :
    PrimeMinimumPairPurity := by
  obtain ⟨defectMajorant, _, hTendsto, hDefect⟩ := hH2
  intro ε hε
  have hsmall : ∀ᶠ X : ℕ in atTop, defectMajorant X < ε :=
    hTendsto.eventually (Iio_mem_nhds hε)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (hDefect.and hsmall)
  refine ⟨X₀, ?_⟩
  intro X hX
  have hdefect := (hX₀ X hX).1
  have hmajorant := (hX₀ X hX).2
  linarith

/-- Positive good density, Mazur's bad-density amplification, total variation,
and prime-pair purity force Collatz. -/
theorem orbitMinimumCollatz_of_prime_pair_purity
    (hGood : MazurGoodDensityGap)
    (hBad : MazurBadDensityGap)
    (hTV : TotalVariationBound)
    (hPurity : PrimeMinimumPairPurity) :
    OrbitMinimumCollatz := by
  by_contra hCollatz
  obtain ⟨γ, hγ, XG, hG⟩ := hGood
  obtain ⟨δ, hδ, XB, hB⟩ := hBad hCollatz
  obtain ⟨C, hC, XTV, _, hTVbound⟩ := hTV
  obtain ⟨XRG, hRG⟩ :=
    native_collatzRateAbsorption C (γ / 4) hC (by linarith)
  obtain ⟨XRB, hRB⟩ :=
    native_collatzRateAbsorption C (δ / 4) hC (by linarith)
  obtain ⟨XP, hP⟩ := hPurity (γ * δ / 4) (by positivity)
  let X : ℕ :=
    max 2 (max XG (max XB (max XTV (max XRG (max XRB XP)))))
  have hX2 : 2 ≤ X := by simp [X]
  have hXG : XG ≤ X := by simp [X]
  have hXB : XB ≤ X := by simp [X]
  have hXTV : XTV ≤ X := by simp [X]
  have hXRG : XRG ≤ X := by simp [X]
  have hXRB : XRB ≤ X := by simp [X]
  have hXP : XP ≤ X := by simp [X]
  have hGoodInteger : γ ≤ integerGoodMass X := hG X hXG
  have hBadInteger : δ ≤ integerBadMass X := hB X hXB
  have hRateGood : C * rate X < γ / 4 := hRG X hXRG
  have hRateBad : C * rate X < δ / 4 := hRB X hXRB
  have hTVGood :
      |primeGoodMass X - integerGoodMass X| ≤ C * rate X := by
    simpa [primeGoodMass, integerGoodMass] using
      hTVbound X hXTV goodMinimumIndicator goodMinimumIndicator_bounded
  have hTVBad :
      |primeBadMass X - integerBadMass X| ≤ C * rate X := by
    simpa [primeBadMass, integerBadMass] using
      hTVbound X hXTV badMinimumIndicator badMinimumIndicator_bounded
  have hPrimeGood : γ / 2 ≤ primeGoodMass X := by
    have hlower := (abs_le.mp hTVGood).1
    linarith
  have hPrimeBad : δ / 2 ≤ primeBadMass X := by
    have hlower := (abs_le.mp hTVBad).1
    linarith
  have hPrimeGoodNonneg : 0 ≤ primeGoodMass X := by linarith
  have hPrimeBadNonneg : 0 ≤ primeBadMass X := by linarith
  have hProduct :
      (γ / 2) * (δ / 2) ≤ primeGoodMass X * primeBadMass X := by
    calc
      (γ / 2) * (δ / 2) ≤ primeGoodMass X * (δ / 2) :=
        mul_le_mul_of_nonneg_right hPrimeGood (by positivity)
      _ ≤ primeGoodMass X * primeBadMass X :=
        mul_le_mul_of_nonneg_left hPrimeBad hPrimeGoodNonneg
  have hPartition := primeGoodMass_add_primeBadMass hX2
  have hSplit := primeMinimumPairPurity_le_good_sq_add_bad_sq X
  have hUpper :
      primeMinimumPairPurityAt X ≤ 1 - γ * δ / 2 := by
    nlinarith
  have hLower :
      1 - γ * δ / 4 ≤ primeMinimumPairPurityAt X := hP X hXP
  nlinarith [mul_pos hγ hδ]

/-- Direct literal moving-H2 closure without a purity-to-support bridge. -/
theorem AHVRPNT_MAZUR_COLLATZ_DIRECT_PAIR_H2_CLOSURE
    (hGood : MazurGoodDensityGap)
    (hBad : MazurBadDensityGap)
    (hVariance : FixedWindowVarianceRate)
    (hH2 : CollatzMaskedMovingPairH2) :
    OrbitMinimumCollatz :=
  orbitMinimumCollatz_of_prime_pair_purity hGood hBad
    (AHVRPNT_COLLATZ_TOTAL_VARIATION_one_input hVariance)
    (primeMinimumPairPurity_of_maskedMovingPairH2 hH2)

end AttackOnCollatz
