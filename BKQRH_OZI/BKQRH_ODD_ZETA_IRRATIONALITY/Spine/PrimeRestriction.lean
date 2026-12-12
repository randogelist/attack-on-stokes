import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.ResidueFilter
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.WeightedCancellation

/-!
Restrict cancellation at all linear twists to the progression of a fixed
weight level. The finite character identity first gives cancellation with
the all-prime denominator. A separate density hypothesis changes that
denominator to the cardinality of the progression.
-/

noncomputable section
namespace BKQ
open Filter
open scoped BigOperators Topology

/-- Only positivity of the limiting relative density at each fixed modulus
is used. No rate and no dependence on the modulus are required. -/
def FixedProgressionDensity : Prop :=
  ∀ M : ℕ, 0 < M → ∃ d : ℝ, 0 < d ∧
    Tendsto (fun X => (((primeWindow 0 X).filter (fun p => M ∣ p - 1)).card : ℝ) /
      ((primeWindow 0 X).card : ℝ)) atTop (𝓝 d)

/-- The extra phase is linear in the prime. The restriction below needs
only the finitely many twists b = a/M for each fixed M. -/
def PrimeTwistLimit (f : ℕ → ℂ) : Prop :=
  ∀ b : ℝ, Tendsto (fun X => (∑ p ∈ primeWindow 0 X,
    f p * phaseChar 1 (b * ((p : ℝ) - 1))) / ((primeWindow 0 X).card : ℂ))
      atTop (𝓝 0)

/-- Orthogonality of additive characters applied to the full finite sum. -/
theorem sum_twists_eq_restricted (M X : ℕ) (hm : 0 < M) (f : ℕ → ℂ) :
    (∑ a ∈ Finset.range M, ∑ p ∈ primeWindow 0 X,
      f p * phaseChar 1 (((a : ℝ) / (M : ℝ)) * ((p : ℝ) - 1))) =
    (∑ p ∈ (primeWindow 0 X).filter (fun p => M ∣ p - 1), f p) * (M : ℂ) := by
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2.1
  rw [← Finset.mul_sum, residue_filter M p hm hprime.one_lt.le]
  by_cases hd : M ∣ p - 1 <;> simp [hd]

private theorem restricted_over_all (M : ℕ) (hm : 0 < M)
    {f : ℕ → ℂ} (ht : PrimeTwistLimit f) :
    Tendsto (fun X => (∑ p ∈ (primeWindow 0 X).filter (fun p => M ∣ p - 1), f p) /
      ((primeWindow 0 X).card : ℂ)) atTop (𝓝 0) := by
  have hz : (M : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hs : Tendsto (fun X => ∑ a ∈ Finset.range M,
      (∑ p ∈ primeWindow 0 X,
        f p * phaseChar 1 (((a : ℝ) / (M : ℝ)) * ((p : ℝ) - 1))) /
        ((primeWindow 0 X).card : ℂ)) atTop (𝓝 0) := by
    have hu := tendsto_finsetSum (Finset.range M)
      (fun a _ => ht ((a : ℝ) / (M : ℝ)))
    simpa only [Finset.sum_const_zero] using hu
  have hdiv := hs.div_const (M : ℂ)
  rw [zero_div] at hdiv
  apply hdiv.congr'
  filter_upwards with X
  rw [← Finset.sum_div, sum_twists_eq_restricted M X hm f,
    div_right_comm, mul_div_cancel_right₀ _ hz]

/-- Divide by the nonzero limiting fraction of primes in the progression. -/
theorem restriction_of_twists (hd : FixedProgressionDensity) (M : ℕ) (hm : 0 < M)
    {f : ℕ → ℂ} (ht : PrimeTwistLimit f) :
    Tendsto (fun X => (∑ p ∈ (primeWindow 0 X).filter (fun p => M ∣ p - 1), f p) /
      (((primeWindow 0 X).filter (fun p => M ∣ p - 1)).card : ℂ)) atTop (𝓝 0) := by
  obtain ⟨d, hpos, hlim⟩ := hd M hm
  have hc : Tendsto (fun X =>
      (((primeWindow 0 X).filter (fun p => M ∣ p - 1)).card : ℂ) /
        ((primeWindow 0 X).card : ℂ)) atTop (𝓝 (d : ℂ)) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_natCast] using
      (Filter.tendsto_ofReal_iff.mpr hlim)
  have hdiv := (restricted_over_all M hm ht).div hc (Complex.ofReal_ne_zero.mpr hpos.ne')
  rw [zero_div] at hdiv
  apply hdiv.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with X hX
  have hmem : 2 ∈ primeWindow 0 X :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two, by simp⟩
  have hcard : ((primeWindow 0 X).card : ℂ) ≠ 0 := by
    have hnat : 0 < (primeWindow 0 X).card := Finset.card_pos.mpr ⟨2, hmem⟩
    exact_mod_cast hnat.ne'
  rw [Pi.div_apply, div_div_div_cancel_right₀ hcard]

/-- The two divisibility requirements amount to a single residue class. -/
theorem levelPrimes_as_progression (k j h X : ℕ) :
    levelPrimes k j h X = (primeWindow 0 X).filter
      (fun p => Nat.lcm (j + 1).factorial (oddOrder k ^ (h + 1)) ∣ p - 1) := by
  ext p
  simp [levelPrimes, primeWindow, Nat.lcm_dvd_iff, and_assoc]

theorem levelCancellation_of_twists (hd : FixedProgressionDensity)
    (k j : ℕ) {f : ℕ → ℂ} (ht : PrimeTwistLimit f) : LevelCancellation k j f := by
  intro h
  have hg : 0 < oddOrder k := by unfold oddOrder; omega
  have hm : 0 < Nat.lcm (j + 1).factorial (oddOrder k ^ (h + 1)) :=
    Nat.lcm_pos (Nat.factorial_pos _) (pow_pos hg _)
  simp_rw [levelPrimes_as_progression]
  exact restriction_of_twists hd _ hm ht

end BKQ
end
