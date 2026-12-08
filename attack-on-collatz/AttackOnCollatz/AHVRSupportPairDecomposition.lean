import AttackOnCollatz.AHVRSupportSharpCapstone

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace AttackOnCollatz

/-!
# One-point/two-point decomposition of the Collatz pair cover

The finite exceptional mass has three terms.  The small-start and heavy-row
terms depend on only one endpoint of the ordered prime pair and are controlled
by the existing prime-count and dyadic residue estimates.  Only the
bad-coalescence term remains genuinely gap-dependent and two-prime.
-/

/-- Small-start part of the symmetric pair cover. -/
def pairSmallIndicator (B p q : ℕ) : ℝ :=
  if p = q then 0
  else if p < q then if p ≤ B then 1 else 0
  else if q ≤ B then 1 else 0

/-- Heavy-parity-row part of the symmetric pair cover. -/
def pairHeavyIndicator (j p q : ℕ) : ℝ :=
  if p = q then 0
  else if p < q then
    if p % (2 ^ (10 * j)) ∈ heavyResidues j then 1 else 0
  else
    if q % (2 ^ (10 * j)) ∈ heavyResidues j then 1 else 0

/-- Gap-dependent bad-coalescence part of the symmetric pair cover. -/
def pairCoalescenceIndicator (t p q : ℕ) : ℝ :=
  if p = q then 0
  else if p < q then
    if p % (2 ^ t) ∈ badCoalescenceResidues t (q - p) then 1 else 0
  else
    if q % (2 ^ t) ∈ badCoalescenceResidues t (p - q) then 1 else 0

/-- The symmetric exceptional indicator is exactly the sum of its three
components. -/
theorem pairExceptionalIndicator_eq_components
    (B t j p q : ℕ) :
    pairExceptionalIndicator B t j p q =
      pairSmallIndicator B p q + pairHeavyIndicator j p q +
        pairCoalescenceIndicator t p q := by
  unfold pairExceptionalIndicator pairRowCoverIndicator pairSmallIndicator
    pairHeavyIndicator pairCoalescenceIndicator
  by_cases hpq : p = q
  · simp [hpq]
  by_cases hlt : p < q
  · simp [hpq, hlt]
  · simp [hpq, hlt]

/-- Three component masses under the uniform ordered-prime-pair law. -/
def pairSmallMass (X B : ℕ) : ℝ :=
  primePairMean X (pairSmallIndicator B)

def pairHeavyMass (X j : ℕ) : ℝ :=
  primePairMean X (pairHeavyIndicator j)

def pairCoalescenceMass (X t : ℕ) : ℝ :=
  primePairMean X (pairCoalescenceIndicator t)

/-- Exact finite decomposition of the exceptional mass. -/
theorem pairExceptionalMass_eq_components (X B t j : ℕ) :
    pairExceptionalMass X B t j =
      pairSmallMass X B + pairHeavyMass X j + pairCoalescenceMass X t := by
  unfold pairExceptionalMass pairSmallMass pairHeavyMass pairCoalescenceMass
  calc
    primePairMean X (pairExceptionalIndicator B t j) =
        primePairMean X (fun p q =>
          pairSmallIndicator B p q + pairHeavyIndicator j p q +
            pairCoalescenceIndicator t p q) := by
      apply congrArg (primePairMean X)
      funext p q
      exact pairExceptionalIndicator_eq_components B t j p q
    _ = primePairMean X
          (fun p q => pairSmallIndicator B p q + pairHeavyIndicator j p q) +
        primePairMean X (pairCoalescenceIndicator t) :=
      primePairMean_add X _ _
    _ = (primePairMean X (pairSmallIndicator B) +
          primePairMean X (pairHeavyIndicator j)) +
        primePairMean X (pairCoalescenceIndicator t) := by
      rw [primePairMean_add]
    _ = _ := by ring

/-- Pointwise nonnegativity transfers to the ordered-pair mean. -/
theorem primePairMean_nonneg_of_pointwise
    (X : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ p q, 0 ≤ f p q) :
    0 ≤ primePairMean X f := by
  unfold primePairMean
  apply mul_nonneg (sq_nonneg _)
  apply Finset.sum_nonneg
  intro p hp
  apply Finset.sum_nonneg
  intro q hq
  exact hf p q

theorem pairSmallIndicator_nonneg (B p q : ℕ) :
    0 ≤ pairSmallIndicator B p q := by
  unfold pairSmallIndicator
  split_ifs <;> norm_num

theorem pairHeavyIndicator_nonneg (j p q : ℕ) :
    0 ≤ pairHeavyIndicator j p q := by
  unfold pairHeavyIndicator
  split_ifs <;> norm_num

theorem pairCoalescenceIndicator_nonneg (t p q : ℕ) :
    0 ≤ pairCoalescenceIndicator t p q := by
  unfold pairCoalescenceIndicator
  split_ifs <;> norm_num

theorem pairSmallMass_nonneg (X B : ℕ) : 0 ≤ pairSmallMass X B :=
  primePairMean_nonneg_of_pointwise X _ (pairSmallIndicator_nonneg B)

theorem pairHeavyMass_nonneg (X j : ℕ) : 0 ≤ pairHeavyMass X j :=
  primePairMean_nonneg_of_pointwise X _ (pairHeavyIndicator_nonneg j)

theorem pairCoalescenceMass_nonneg (X t : ℕ) :
    0 ≤ pairCoalescenceMass X t :=
  primePairMean_nonneg_of_pointwise X _ (pairCoalescenceIndicator_nonneg t)

/-- The one-prime endpoint indicators controlling the first two components. -/
def smallPrimeIndicator (B p : ℕ) : ℝ :=
  if p ≤ B then 1 else 0

def heavyPrimeIndicator (j p : ℕ) : ℝ :=
  if p % (2 ^ (10 * j)) ∈ heavyResidues j then 1 else 0

def heavyPrimeMean (X j : ℕ) : ℝ :=
  primeMean X (heavyPrimeIndicator j)

theorem pairSmallIndicator_le_endpoint_sum (B p q : ℕ) :
    pairSmallIndicator B p q ≤
      smallPrimeIndicator B p + smallPrimeIndicator B q := by
  unfold pairSmallIndicator smallPrimeIndicator
  split_ifs <;> norm_num

theorem pairHeavyIndicator_le_endpoint_sum (j p q : ℕ) :
    pairHeavyIndicator j p q ≤
      heavyPrimeIndicator j p + heavyPrimeIndicator j q := by
  unfold pairHeavyIndicator heavyPrimeIndicator
  split_ifs <;> norm_num

/-- An endpoint sum under the ordered pair law is twice its one-prime mean. -/
theorem primePairMean_endpoint_sum
    (X : ℕ) (hX : 2 ≤ X) (f : ℕ → ℝ) :
    primePairMean X (fun p q => f p + f q) = 2 * primeMean X f := by
  calc
    primePairMean X (fun p q => f p + f q) =
        primePairMean X
          (fun p q => f p * (1 : ℝ) + (1 : ℝ) * f q) := by
      apply congrArg (primePairMean X)
      funext p q
      ring
    _ = primePairMean X (fun p q => f p * (1 : ℝ)) +
        primePairMean X (fun p q => (1 : ℝ) * f q) :=
      primePairMean_add X _ _
    _ = primeMean X f * primeMean X (fun _ : ℕ => (1 : ℝ)) +
        primeMean X (fun _ : ℕ => (1 : ℝ)) * primeMean X f := by
      rw [primePairMean_product, primePairMean_product]
    _ = 2 * primeMean X f := by
      rw [primeMean_one hX]
      ring

/-- The small-start pair mass is a one-prime error. -/
theorem pairSmallMass_le (X B : ℕ) (hX : 2 ≤ X) :
    pairSmallMass X B ≤
      2 * ((B : ℝ) / ((primesUpTo X).card : ℝ)) := by
  calc
    pairSmallMass X B ≤
        primePairMean X (fun p q =>
          smallPrimeIndicator B p + smallPrimeIndicator B q) :=
      primePairMean_mono X _ _
        (fun p _ q _ => pairSmallIndicator_le_endpoint_sum B p q)
    _ = 2 * primeMean X (smallPrimeIndicator B) :=
      primePairMean_endpoint_sum X hX (smallPrimeIndicator B)
    _ ≤ 2 * ((B : ℝ) / ((primesUpTo X).card : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa [smallPrimeIndicator] using smallPrimeMean_le X B

/-- The heavy-row pair mass is likewise controlled by one-prime residue mass. -/
theorem pairHeavyMass_le_endpointMean (X j : ℕ) (hX : 2 ≤ X) :
    pairHeavyMass X j ≤ 2 * heavyPrimeMean X j := by
  calc
    pairHeavyMass X j ≤
        primePairMean X (fun p q =>
          heavyPrimeIndicator j p + heavyPrimeIndicator j q) :=
      primePairMean_mono X _ _
        (fun p _ q _ => pairHeavyIndicator_le_endpoint_sum j p q)
    _ = 2 * primeMean X (heavyPrimeIndicator j) :=
      primePairMean_endpoint_sum X hX (heavyPrimeIndicator j)
    _ = 2 * heavyPrimeMean X j := rfl

/-- The heavy residue set lies in its defining dyadic range. -/
theorem heavyResidues_subset_range (j : ℕ) :
    heavyResidues j ⊆ Finset.range (2 ^ (10 * j)) := by
  intro r hr
  exact (Finset.mem_filter.mp hr).1

/-- Native one-prime estimate for the heavy pair component. -/
theorem native_pairHeavyMass_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ X j : ℕ, 2 ≤ X → ((2 : ℕ) ^ (10 * j)) ^ 2 ≤ X →
        pairHeavyMass X j ≤
          2 * (C * heavyFractionBound j +
            ((primesUpTo X).card : ℝ)⁻¹) := by
  obtain ⟨C, hC, hUpper⟩ := native_primeResidueUpper
  refine ⟨C, hC, ?_⟩
  intro X j hX hmod
  have hSingle :
      heavyPrimeMean X j ≤
        C * heavyFractionBound j +
          ((primesUpTo X).card : ℝ)⁻¹ := by
    calc
      heavyPrimeMean X j =
          (((primesUpTo X).filter
              (fun p => p % (2 ^ (10 * j)) ∈ heavyResidues j)).card : ℝ) /
            ((primesUpTo X).card : ℝ) := by
        unfold heavyPrimeMean heavyPrimeIndicator
        rw [primeMean_indicator_eq_fraction]
      _ ≤ C *
            (((heavyResidues j).card : ℝ) / (2 : ℝ) ^ (10 * j)) +
          ((primesUpTo X).card : ℝ)⁻¹ :=
        hUpper X (10 * j) hX hmod (heavyResidues j)
          (heavyResidues_subset_range j)
      _ ≤ C * heavyFractionBound j +
          ((primesUpTo X).card : ℝ)⁻¹ := by
        exact add_le_add_right
          (mul_le_mul_of_nonneg_left (heavyFraction_le j) hC.le) _
  exact (pairHeavyMass_le_endpointMean X j hX).trans
    (mul_le_mul_of_nonneg_left hSingle (by norm_num))

/-- Elementary one-prime decay requirements for a moving pair-cover schedule. -/
structure PairCoverOnePointDecay (schedule : PairCoverSchedule) : Prop where
  cutoff_ge_two : ∀ᶠ X : ℕ in atTop, 2 ≤ X
  heavy_modulus :
    ∀ᶠ X : ℕ in atTop,
      ((2 : ℕ) ^ (10 * schedule.heavyDepth X)) ^ 2 ≤ X
  small_ratio_zero :
    Tendsto
      (fun X : ℕ =>
        (schedule.barrier X : ℝ) / ((primesUpTo X).card : ℝ))
      atTop (𝓝 0)
  heavy_fraction_zero :
    Tendsto
      (fun X : ℕ => heavyFractionBound (schedule.heavyDepth X))
      atTop (𝓝 0)
  inverse_prime_count_zero :
    Tendsto
      (fun X : ℕ => ((primesUpTo X).card : ℝ)⁻¹)
      atTop (𝓝 0)

/-- Reduced moving input: the one-prime errors decay elementarily and only the
bad-coalescence pair mass remains as a two-prime correlation statement. -/
def CollatzMovingPairCoalescenceMassZero : Prop :=
  ∃ schedule : PairCoverSchedule,
    (∀ᶠ X : ℕ in atTop,
      PairCoverScale X (schedule.barrier X)
        (schedule.coalescenceDepth X) (schedule.heavyDepth X)) ∧
    PairCoverOnePointDecay schedule ∧
    Tendsto
      (fun X : ℕ =>
        pairCoalescenceMass X (schedule.coalescenceDepth X))
      atTop (𝓝 0)

/-- The reduced coalescence-only input reconstructs the full exceptional-mass
provider. -/
theorem exceptionalMassZero_of_coalescenceMassZero
    (hReduced : CollatzMovingPairCoalescenceMassZero) :
    CollatzMovingPairExceptionalMassZero := by
  obtain ⟨schedule, hScale, hOnePoint, hCoalescence⟩ := hReduced
  obtain ⟨C, hC, hHeavyBound⟩ := native_pairHeavyMass_bound
  refine ⟨schedule, hScale, ?_⟩
  have hSmallBound :
      ∀ᶠ X : ℕ in atTop,
        pairSmallMass X (schedule.barrier X) ≤
          2 * ((schedule.barrier X : ℝ) /
            ((primesUpTo X).card : ℝ)) := by
    filter_upwards [hOnePoint.cutoff_ge_two] with X hX
    exact pairSmallMass_le X (schedule.barrier X) hX
  have hSmallTendsto :
      Tendsto (fun X : ℕ => pairSmallMass X (schedule.barrier X))
        atTop (𝓝 0) := by
    apply squeeze_zero'
      (Filter.Eventually.of_forall
        (fun X => pairSmallMass_nonneg X (schedule.barrier X)))
      hSmallBound
    simpa only [mul_zero] using hOnePoint.small_ratio_zero.const_mul 2
  have hHeavyBoundEventual :
      ∀ᶠ X : ℕ in atTop,
        pairHeavyMass X (schedule.heavyDepth X) ≤
          2 * (C * heavyFractionBound (schedule.heavyDepth X) +
            ((primesUpTo X).card : ℝ)⁻¹) := by
    filter_upwards [hOnePoint.cutoff_ge_two, hOnePoint.heavy_modulus]
      with X hX hmod
    exact hHeavyBound X (schedule.heavyDepth X) hX hmod
  have hHeavyUpperTendsto :
      Tendsto
        (fun X : ℕ =>
          2 * (C * heavyFractionBound (schedule.heavyDepth X) +
            ((primesUpTo X).card : ℝ)⁻¹))
        atTop (𝓝 0) := by
    have hCHeavy :
        Tendsto
          (fun X : ℕ => C * heavyFractionBound (schedule.heavyDepth X))
          atTop (𝓝 0) := by
      simpa only [mul_zero] using
        hOnePoint.heavy_fraction_zero.const_mul C
    have hSum := hCHeavy.add hOnePoint.inverse_prime_count_zero
    simpa only [zero_add, mul_zero] using hSum.const_mul 2
  have hHeavyTendsto :
      Tendsto (fun X : ℕ => pairHeavyMass X (schedule.heavyDepth X))
        atTop (𝓝 0) := by
    exact squeeze_zero'
      (Filter.Eventually.of_forall
        (fun X => pairHeavyMass_nonneg X (schedule.heavyDepth X)))
      hHeavyBoundEventual hHeavyUpperTendsto
  have hSumTendsto :
      Tendsto
        (fun X : ℕ =>
          pairSmallMass X (schedule.barrier X) +
            (pairHeavyMass X (schedule.heavyDepth X) +
              pairCoalescenceMass X (schedule.coalescenceDepth X)))
        atTop (𝓝 0) := by
    simpa only [zero_add, add_zero] using
      hSmallTendsto.add (hHeavyTendsto.add hCoalescence)
  apply hSumTendsto.congr'
  exact Filter.Eventually.of_forall (fun X => by
    rw [pairExceptionalMass_eq_components]
    ring)

/-- Literature-aligned closure with the sole two-prime input isolated as the
moving bad-coalescence mass. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_COALESCENCE_MASS_CLOSURE
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (hReduced : CollatzMovingPairCoalescenceMassZero) :
    PublishedOrdinaryCollatz :=
  AHVRPNT_MAZUR_PUBLISHED_COLLATZ_EXCEPTIONAL_MASS_CLOSURE
    hMazur hVariance
    (exceptionalMassZero_of_coalescenceMassZero hReduced)

/-- Principal-sharp version of the reduced coalescence-mass capstone. -/
theorem AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_COALESCENCE_MASS_CLOSURE
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity)
    (hReduced : CollatzMovingPairCoalescenceMassZero) :
    PublishedOrdinaryCollatz :=
  AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_EXCEPTIONAL_MASS_CLOSURE
    hSharp hBlocks hMazur
    (exceptionalMassZero_of_coalescenceMassZero hReduced)

end AttackOnCollatz
