import AttackOnCollatz.AHVRSupportPairPurity

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Exact prime-pair purity equivalence

The reverse implication was proved by the Mazur good/bad density separation.
This module supplies the elementary forward implication and packages the exact
conditional equivalence.
-/

/-- Under Collatz every ordered prime pair has the same orbit minimum. -/
theorem primeMinimumPairPurityAt_eq_one_of_collatz
    (hCollatz : OrbitMinimumCollatz)
    {X : ℕ} (hX : 2 ≤ X) :
    primeMinimumPairPurityAt X = 1 := by
  have hPairMean :
      primePairMean X sameMinimumIndicator =
        primePairMean X (fun _ _ => (1 : ℝ) * 1) := by
    unfold primePairMean
    apply congrArg (fun y : ℝ =>
      (((primesUpTo X).card : ℝ)⁻¹) ^ 2 * y)
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    have hpStart : p ∈ starts X := (Finset.mem_filter.mp hp).1
    have hqStart : q ∈ starts X := (Finset.mem_filter.mp hq).1
    have hpPos : 0 < p := by
      change p ∈ Finset.Icc 1 X at hpStart
      have hpOne := (Finset.mem_Icc.mp hpStart).1
      omega
    have hqPos : 0 < q := by
      change q ∈ Finset.Icc 1 X at hqStart
      have hqOne := (Finset.mem_Icc.mp hqStart).1
      omega
    simp [sameMinimumIndicator, hCollatz p hpPos, hCollatz q hqPos]
  calc
    primeMinimumPairPurityAt X =
        primePairMean X sameMinimumIndicator := rfl
    _ = primePairMean X (fun _ _ => (1 : ℝ) * 1) := hPairMean
    _ = primeMean X (fun _ => (1 : ℝ)) *
        primeMean X (fun _ => (1 : ℝ)) := by
      simpa using
        (primePairMean_product X (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)))
    _ = 1 := by simp only [primeMean_one hX, one_mul]

/-- Collatz implies asymptotic prime-pair purity without any analytic input. -/
theorem primeMinimumPairPurity_of_collatz
    (hCollatz : OrbitMinimumCollatz) :
    PrimeMinimumPairPurity := by
  intro ε hε
  refine ⟨2, ?_⟩
  intro X hX
  rw [primeMinimumPairPurityAt_eq_one_of_collatz hCollatz hX]
  linarith

/-- Under the two Mazur density gaps and total variation, Collatz is equivalent
to prime-pair purity. -/
theorem orbitMinimumCollatz_iff_primeMinimumPairPurity
    (hGood : MazurGoodDensityGap)
    (hBad : MazurBadDensityGap)
    (hTV : TotalVariationBound) :
    OrbitMinimumCollatz ↔ PrimeMinimumPairPurity := by
  constructor
  · exact primeMinimumPairPurity_of_collatz
  · exact orbitMinimumCollatz_of_prime_pair_purity hGood hBad hTV

/-- AHVRPNT-facing exact pair-purity equivalence. -/
theorem AHVRPNT_ORBIT_MINIMUM_COLLATZ_IFF_PAIR_PURITY
    (hGood : MazurGoodDensityGap)
    (hBad : MazurBadDensityGap)
    (hVariance : FixedWindowVarianceRate) :
    OrbitMinimumCollatz ↔ PrimeMinimumPairPurity :=
  orbitMinimumCollatz_iff_primeMinimumPairPurity hGood hBad
    (AHVRPNT_COLLATZ_TOTAL_VARIATION_one_input hVariance)

end AttackOnCollatz
