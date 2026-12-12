import OddZeta.Uniform10r3.Spine.ResidueEnergy
import OddZeta.Uniform10r3.Spine.ResidueBlocks
import OddZeta.Uniform10r3.Spine.WeightControl
import OddZeta.Uniform10r3.Spine.WeightCriterion
import OddZeta.Uniform10r3.Spine.Samples
import OddZeta.Uniform10r3.Spine.ReversePowers
import OddZeta.Uniform10r3.Spine.Circles
import OddZeta.Uniform10r3.Spine.ClassMinor
import OddZeta.Uniform10r3.Spine.FiniteUpper
import OddZeta.Uniform10r3.Spine.PearsonRank
import OddZeta.Uniform10r3.Spine.MatchSpan
import OddZeta.Uniform10r3.Spine.RaiseAll
import OddZeta.Uniform10r3.Spine.TuplePrimitive
import OddZeta.Uniform10r3.Spine.SeedBoundary
import OddZeta.Uniform10r3.Spine.SeedMultiplicity
import OddZeta.Uniform10r3.Spine.SeedZero
import OddZeta.Uniform10r3.Spine.Lift
import OddZeta.Uniform10r3.Spine.Poles
import OddZeta.Uniform10r3.Spine.FiniteSolution
import OddZeta.Uniform10r3.Spine.ClassBounds
import OddZeta.Uniform10r3.Spine.Vandermonde
import OddZeta.Uniform10r3.Spine.Expansion
import OddZeta.Uniform10r3.Spine.Denominator
import OddZeta.Uniform10r3.Spine.Valuations

/-!
The uniform target and its reduction to explicit statements about the concrete
derivative Hankel matrix. No proof of the remaining hypotheses is assumed
globally. The unconditional endpoint is still open.
-/
noncomputable section
namespace UniformOddZeta
open Filter

/-- The intended theorem in the same Riemann zeta convention as Solution6r. -/
def Target : Prop := ∀ r : ℕ, Odd r → 3 ≤ r →
  ∃ s : ℕ, Odd s ∧ r + 2 ≤ s ∧ 3 * s < 10 * r ∧
    ∀ q : ℚ, riemannZeta (s : ℂ) ≠ (q : ℂ)

/-- Paper p. 2, the finite linear-form expansion. -/
def Expansion (r : ℕ) : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ e ≤ 2 * halfDegree r t, IsForm r (moment r t e)

/-- For the concrete weight, summation is reduced to an identity before summing. -/
theorem expansion_of_poles (r : ℕ)
    (hp : ∀ᶠ t : ℕ in atTop, ∀ e ≤ 2 * halfDegree r t, PoleIdentity r t e) :
    Expansion r := by
  exact hp.mono fun _ h e he => form_of_poles (h e he)

/-- Paper pp. 9-10. A cofinal sequence suffices here. -/
def Nonvanishing (r : ℕ) : Prop :=
  ∃ᶠ t : ℕ in atTop, ∃ I J : Pick r t, delta r t I J ≠ 0

theorem nonvanishing_of_rank (r : ℕ)
    (h : ∃ᶠ t : ℕ in atTop, size r t ≤ (hankel r t).rank) : Nonvanishing r :=
  h.mono (fun t ht => pick_of_rank r t ht)

/-- Paper pp. 3-4. The index sets may vary with the scale. -/
def UpperEstimate (r : ℕ) : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ I J : Pick r t, delta r t I J ≠ 0 →
    scaledLog r t (delta r t I J) ≤ analyticRate (ratio r) + 1 / 1000

/-- Paper pp. 5-8, including the fixed common denominator under rationality.
The free real g cancels exactly, including when instantiated with Euler's constant. -/
def LowerEstimate (r : ℕ) : Prop :=
  RationalWindow r → ∃ g : ℝ, ∀ᶠ t : ℕ in atTop, ∀ I J : Pick r t,
    delta r t I J ≠ 0 → RatValue (delta r t I J) →
    arithmeticRate (ratio r) g - 1 / 1000 ≤ scaledLog r t (delta r t I J)

/-- Verify that the Fourier calculation uses the energy in the comparison. -/
theorem energy_eq (x : ℝ) :
    Fourier.energy (U1 x) (U2 x) (U3 x) (U4 x) (C x) = T x := rfl

theorem irrational_of_estimates (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (hexp : Expansion r) (hnv : Nonvanishing r)
    (hup : UpperEstimate r) (hlo : LowerEstimate r) :
    ∃ s : ℕ, Window r s ∧ Irrational (OddZeta.zetaR s) := by
  classical
  by_contra hnone
  have hall : RationalWindow r := by
    intro s hw
    by_contra hnot
    exact hnone ⟨s, hw, hnot⟩
  obtain ⟨g, hl⟩ := hlo hall
  unfold Expansion at hexp
  unfold UpperEstimate at hup
  unfold Nonvanishing at hnv
  obtain ⟨t, ⟨I, J, hn⟩, ht, hu, hb⟩ :=
    (hnv.and_eventually (hexp.and (hup.and hl))).exists
  have hq := rational_minor hr hall ht I J
  exact incompatible_estimates r hr h3 g (scaledLog r t (delta r t I J))
    (hb I J hn hq) (hu I J hn)

/-- This implication has four explicit hypotheses and is not the unconditional target. -/
theorem target_of_estimates
    (expansion : ∀ r : ℕ, Odd r → 3 ≤ r → Expansion r)
    (nonvanishing : ∀ r : ℕ, Odd r → 3 ≤ r → Nonvanishing r)
    (upper : ∀ r : ℕ, Odd r → 3 ≤ r → UpperEstimate r)
    (lower : ∀ r : ℕ, Odd r → 3 ≤ r → LowerEstimate r) : Target := by
  intro r hr h3
  obtain ⟨s, ⟨ho, hl, hu⟩, hi⟩ :=
    irrational_of_estimates r hr h3 (expansion r hr h3) (nonvanishing r hr h3)
      (upper r hr h3) (lower r hr h3)
  exact ⟨s, ho, hl, hu, OddZeta.riemannZeta_ne_ratCast_of_irrational (by omega) hi⟩

/-- A more concrete entry point. The first two inputs refer to the un-summed
pole identity and the rank of the full moment matrix respectively. -/
theorem target_of_poles_and_rank
    (poles : ∀ r : ℕ, Odd r → 3 ≤ r →
      ∀ᶠ t : ℕ in atTop, ∀ e ≤ 2 * halfDegree r t, PoleIdentity r t e)
    (rank : ∀ r : ℕ, Odd r → 3 ≤ r →
      ∃ᶠ t : ℕ in atTop, size r t ≤ (hankel r t).rank)
    (upper : ∀ r : ℕ, Odd r → 3 ≤ r → UpperEstimate r)
    (lower : ∀ r : ℕ, Odd r → 3 ≤ r → LowerEstimate r) : Target :=
  target_of_estimates
    (fun r hr h3 => expansion_of_poles r (poles r hr h3))
    (fun r hr h3 => nonvanishing_of_rank r (rank r hr h3))
    upper lower

theorem expansion_of_fractions (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (hp : ∀ᶠ t : ℕ in atTop, ∀ e ≤ 2 * halfDegree r t, ProperFractions r t e) :
    Expansion r :=
  expansion_of_poles r (hp.mono fun _ h e he =>
    poles_of_raw (raw_of_fractions hr h3 (h e he)))

theorem expansion (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) : Expansion r :=
  Filter.Eventually.of_forall fun t e he => actual_form r t e hr h3 he

/-- Only the cofinal rank bound and the two asymptotic estimates remain. -/
theorem target_of_rank_and_rates
    (rank : ∀ r : ℕ, Odd r → 3 ≤ r →
      ∃ᶠ t : ℕ in atTop, size r t ≤ (hankel r t).rank)
    (upper : ∀ r : ℕ, Odd r → 3 ≤ r → UpperEstimate r)
    (lower : ∀ r : ℕ, Odd r → 3 ≤ r → LowerEstimate r) : Target :=
  target_of_estimates expansion
    (fun r hr h3 => nonvanishing_of_rank r (rank r hr h3)) upper lower

theorem actual_rational_minor (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (h : RationalWindow r) (I J : Pick r t) : RatValue (delta r t I J) :=
  rational_minor hr h (fun e he => actual_form r t e hr h3 he) I J

/-- Sufficient local arithmetic input with the denominator chosen before the scale. -/
def FixedDenominatorBound (r : ℕ) : Prop :=
  ∀ Q : ℕ, ClearsWindow r Q →
    ∃ g : ℝ, ∀ᶠ t : ℕ in atTop, ∀ I J : Pick r t,
      ∀ a : ℚ, (a : ℝ) = delta r t I J → a ≠ 0 →
        arithmeticRate (ratio r) g - 1 / 1000 ≤ scaledLog r t a

theorem lower_of_fixed_denominator (r : ℕ) (hr : Odd r)
    (h : FixedDenominatorBound r) : LowerEstimate r := by
  intro hall
  obtain ⟨Q, hQ⟩ := clears_of_rational r hr hall
  obtain ⟨g, hg⟩ := h Q hQ
  refine ⟨g, hg.mono ?_⟩
  intro t ht I J hn hq
  obtain ⟨a, ha⟩ := hq
  have ha0 : a ≠ 0 := by
    intro hz
    apply hn
    rw [← ha, hz, Rat.cast_zero]
  have hv := ht I J a ha ha0
  rwa [ha] at hv

/-- It suffices to estimate the rational number obtained by multiplying each
row by the fixed common denominator. Its logarithmic cost is absorbed here. -/
def ClearedEstimate (r : ℕ) : Prop :=
  ∀ Q : ℕ, ClearsWindow r Q →
    ∃ g : ℝ, ∀ᶠ t : ℕ in atTop, ∀ I J : Pick r t,
      ∀ a : ℚ, (a : ℝ) = delta r t I J → a ≠ 0 →
        arithmeticRate (ratio r) g - 1 / 2000 ≤
          scaledLog r t ((Q : ℝ) ^ size r t * a)

theorem lower_of_cleared (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (h : ClearedEstimate r) : LowerEstimate r := by
  apply lower_of_fixed_denominator r hr
  intro Q hQ
  obtain ⟨g, hg⟩ := h Q hQ
  have hc : ∀ᶠ t : ℕ in atTop,
      Real.log ((Q : ℝ) ^ size r t) / ((r : ℝ) * M t)^2 < 1 / 2000 :=
    (fixed_denominator_cost r hr h3 Q).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2000 by norm_num))
  refine ⟨g, (hg.and hc).mono ?_⟩
  intro t ht I J a ha ha0
  have hb := ht.1 I J a ha ha0
  have hz : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.1.ne'
  have hn : (a : ℝ) ≠ 0 := by exact_mod_cast ha0
  unfold scaledLog at hb ⊢
  rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg Q) _),
    Real.log_mul (pow_ne_zero _ hz) (abs_ne_zero.mpr hn), add_div] at hb
  linarith only [hb, ht.2]

/-- A rank-free criterion. It suffices to rule out short linearly recurrent
models for the initial moments satisfying the first 2s Pearson tests. -/
theorem target_of_exclusion_and_rates
    (exclude : ∀ r : ℕ, Odd r → 3 ≤ r →
      ∃ᶠ t : ℕ in atTop, ¬FiniteModel r t)
    (upper : ∀ r : ℕ, Odd r → 3 ≤ r → UpperEstimate r)
    (lower : ∀ r : ℕ, Odd r → 3 ≤ r → LowerEstimate r) : Target := by
  refine target_of_rank_and_rates ?_ upper lower
  intro r hr h3
  exact ((exclude r hr h3).and_eventually (eventually_ge_atTop 1)).mono
    fun t ht => rank_of_no_model r t hr h3 ht.2 ht.1

/-- The first premise now concerns only finite odd functionals tested on
all polynomials and matching the first r + width r moments. -/
theorem target_of_no_finite_solution_and_rates
    (exclude : ∀ r : ℕ, Odd r → 3 ≤ r →
      ∃ᶠ t : ℕ in atTop, ¬FiniteSolution r t)
    (upper : ∀ r : ℕ, Odd r → 3 ≤ r → UpperEstimate r)
    (lower : ∀ r : ℕ, Odd r → 3 ≤ r → LowerEstimate r) : Target := by
  refine target_of_exclusion_and_rates ?_ upper lower
  intro r hr h3
  exact ((exclude r hr h3).and_eventually (eventually_ge_atTop 1)).mono
    fun t ht hm => ht.1 (finite_solution_of_model r t hr h3 ht.2 hm)

/-- The arithmetic input may work after clearing the fixed denominator. -/
theorem target_of_exclusion_upper_cleared
    (exclude : ∀ r : ℕ, Odd r → 3 ≤ r →
      ∃ᶠ t : ℕ in atTop, ¬FiniteSolution r t)
    (upper : ∀ r : ℕ, Odd r → 3 ≤ r → UpperEstimate r)
    (cleared : ∀ r : ℕ, Odd r → 3 ≤ r → ClearedEstimate r) : Target :=
  target_of_no_finite_solution_and_rates exclude upper
    fun r hr h3 => lower_of_cleared r hr h3 (cleared r hr h3)

def PrimeEstimates (r : ℕ) : Prop :=
  ∀ Q : ℕ, ClearsWindow r Q →
    ∃ g : ℝ, ∀ᶠ t : ℕ in atTop, ∀ I J : Pick r t,
      ∀ a : ℚ, (a : ℝ) = delta r t I J → a ≠ 0 →
        PrimeCertificate r t g ((Q : ℚ) ^ size r t * a)

theorem cleared_of_prime_estimates (r : ℕ) (h : PrimeEstimates r) : ClearedEstimate r := by
  intro Q hQ
  obtain ⟨g, hg⟩ := h Q hQ
  refine ⟨g, hg.mono ?_⟩
  intro t ht I J a ha ha0
  have hq : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ.1.ne'
  have hb := certificate_lower r t g ((Q : ℚ) ^ size r t * a)
    (mul_ne_zero (pow_ne_zero _ hq) ha0) (ht I J a ha ha0)
  push_cast at hb
  exact hb

theorem target_of_exclusion_upper_primes
    (exclude : ∀ r : ℕ, Odd r → 3 ≤ r →
      ∃ᶠ t : ℕ in atTop, ¬FiniteSolution r t)
    (upper : ∀ r : ℕ, Odd r → 3 ≤ r → UpperEstimate r)
    (primes : ∀ r : ℕ, Odd r → 3 ≤ r → PrimeEstimates r) : Target :=
  target_of_exclusion_upper_cleared exclude upper
    fun r hr h3 => cleared_of_prime_estimates r (primes r hr h3)

/-- The nonvanishing input follows from the concrete Pearson proof. -/
theorem target_of_rates
    (upper : ∀ r : ℕ, Odd r → 3 ≤ r → UpperEstimate r)
    (lower : ∀ r : ℕ, Odd r → 3 ≤ r → LowerEstimate r) : Target :=
  target_of_rank_and_rates
    (fun r hr h3 => (eventual_rank r hr h3).frequently) upper lower

theorem target_of_upper_and_primes
    (upper : ∀ r : ℕ, Odd r → 3 ≤ r → UpperEstimate r)
    (primes : ∀ r : ℕ, Odd r → 3 ≤ r → PrimeEstimates r) : Target :=
  target_of_rates upper fun r hr h3 =>
    lower_of_cleared r hr h3 (cleared_of_prime_estimates r (primes r hr h3))

/-- The upper estimate can be established solely for finite truncations. -/
theorem target_of_finite_bounds
    (upper : ∀ r : ℕ, Odd r → 3 ≤ r → FiniteUpper r)
    (primes : ∀ r : ℕ, Odd r → 3 ≤ r → PrimeEstimates r) : Target :=
  target_of_upper_and_primes (fun r hr h3 => finite_upper_limit r hr h3 (upper r hr h3)) primes

/-- Scalar sufficient conditions, with no free rank parameter. -/
theorem target_of_weight_and_primes
    (upper : ∀ r : ℕ, Odd r → 3 ≤ r → Sampling.WeightEstimate r)
    (primes : ∀ r : ℕ, Odd r → 3 ≤ r → PrimeEstimates r) : Target :=
  target_of_finite_bounds
    (fun r hr h3 => Sampling.finite_upper_of_weight r hr h3 (upper r hr h3)) primes

/-- Actual upper estimate, independent of any arithmetic assumption. -/
theorem upper_estimate (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) : UpperEstimate r :=
  finite_upper_limit r hr h3 (Sampling.finite_upper r hr h3)

theorem target_of_lower
    (lower : ∀ r : ℕ, Odd r → 3 ≤ r → LowerEstimate r) : Target :=
  target_of_rates upper_estimate lower

theorem target_of_primes
    (primes : ∀ r : ℕ, Odd r → 3 ≤ r → PrimeEstimates r) : Target :=
  target_of_upper_and_primes upper_estimate primes

#print axioms UniformOddZeta.upper_estimate
#print axioms UniformOddZeta.target_of_lower
#print axioms UniformOddZeta.target_of_primes
#check UniformOddZeta.target_of_lower
#check UniformOddZeta.target_of_primes
#print axioms UniformOddZeta.Sampling.determinant_from_weight
#print axioms UniformOddZeta.Sampling.finite_upper_of_weight
#print axioms UniformOddZeta.target_of_weight_and_primes
#check UniformOddZeta.target_of_weight_and_primes
#print axioms UniformOddZeta.Sampling.finite_comparison
#print axioms UniformOddZeta.Sampling.sample_det_square
#print axioms UniformOddZeta.Sampling.complexTrunc_norm
#print axioms UniformOddZeta.Alternant.alternant_bound
#print axioms UniformOddZeta.Fourier.vandermonde_log
#print axioms UniformOddZeta.Fourier.circle_alternants
#print axioms UniformOddZeta.reversed_sum
#print axioms UniformOddZeta.reversed_det
#print axioms UniformOddZeta.picked_alternants
#print axioms UniformOddZeta.Fourier.circle_bound
#print axioms UniformOddZeta.trunc_bound
#print axioms UniformOddZeta.finite_upper_limit
#print axioms UniformOddZeta.minor_order
#print axioms UniformOddZeta.class_minor
#print axioms UniformOddZeta.target_of_finite_bounds
#check UniformOddZeta.target_of_finite_bounds
#print axioms UniformOddZeta.seed_orders
#print axioms UniformOddZeta.seed_zero
#print axioms UniformOddZeta.seed_excluded
#print axioms UniformOddZeta.fits_step
#print axioms UniformOddZeta.exclude_finite_solution
#print axioms UniformOddZeta.pearson_rank
#print axioms UniformOddZeta.target_of_rates
#check UniformOddZeta.pearson_rank
#check UniformOddZeta.target_of_rates
#print axioms UniformOddZeta.target_of_upper_and_primes
#check UniformOddZeta.target_of_upper_and_primes
#print axioms UniformOddZeta.block_allocation
#print axioms UniformOddZeta.block_variance
#print axioms UniformOddZeta.Distance.energy_triangle
#print axioms UniformOddZeta.Distance.triangle_two
#print axioms UniformOddZeta.Distance.direct_rate
#print axioms UniformOddZeta.local_to_global
#print axioms UniformOddZeta.certificate_lower
#print axioms UniformOddZeta.target_of_exclusion_upper_primes
#check UniformOddZeta.target_of_exclusion_upper_primes
#print axioms UniformOddZeta.target_of_exclusion_upper_cleared
#check UniformOddZeta.target_of_exclusion_upper_cleared
#print axioms UniformOddZeta.size_ratio_tendsto
#print axioms UniformOddZeta.fixed_denominator_cost
#print axioms UniformOddZeta.lower_of_cleared
#print axioms UniformOddZeta.exists_annihilator
#print axioms UniformOddZeta.all_composition_tests
#print axioms UniformOddZeta.finite_solution_of_model
#print axioms UniformOddZeta.rank_of_no_finite_solution
#print axioms UniformOddZeta.target_of_no_finite_solution_and_rates
#check UniformOddZeta.target_of_no_finite_solution_and_rates
#print axioms UniformOddZeta.finite_extension
#print axioms UniformOddZeta.finite_model_of_defect
#print axioms UniformOddZeta.target_of_exclusion_and_rates
#check UniformOddZeta.target_of_exclusion_and_rates
#print axioms UniformOddZeta.kernel_growth
#print axioms UniformOddZeta.hankel_step
#print axioms UniformOddZeta.defect_relation
#check UniformOddZeta.defect_relation
#print axioms UniformOddZeta.proper_deriv_decay
#print axioms UniformOddZeta.primitive_decay
#print axioms UniformOddZeta.difference_expansion
#print axioms UniformOddZeta.moment_relation
#check UniformOddZeta.moment_relation
#print axioms UniformOddZeta.hasSum_moment
#print axioms UniformOddZeta.pearson_relation
#print axioms UniformOddZeta.sum_difference
#print axioms UniformOddZeta.pearson_derivative_step
#print axioms UniformOddZeta.pearson_derivative_boundary
#print axioms UniformOddZeta.lower_of_fixed_denominator
#print axioms UniformOddZeta.actual_rational_minor
#print axioms UniformOddZeta.actual_form
#print axioms UniformOddZeta.expansion
#print axioms UniformOddZeta.target_of_rank_and_rates
#check UniformOddZeta.target_of_rank_and_rates
#print axioms UniformOddZeta.expansion_of_fractions
#print axioms UniformOddZeta.target_of_poles_and_rank
#print axioms UniformOddZeta.uniform_gap
#print axioms UniformOddZeta.rational_minor
#print axioms UniformOddZeta.expansion_of_poles
#print axioms UniformOddZeta.class_variance
#print axioms UniformOddZeta.pearson_finite
#print axioms UniformOddZeta.Fourier.finite_series_bound
#print axioms UniformOddZeta.exists_nonzero_minor
#print axioms UniformOddZeta.Fourier.finite_weight_bound
#print axioms UniformOddZeta.target_of_estimates
#check UniformOddZeta.target_of_estimates

end UniformOddZeta
