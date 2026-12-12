import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.WeightLevels
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.MassGrowth

/-!
Each prime selected by a level contributes at least one half to the
entire mass. Thus cancellation on the unweighted progression survives
division by the full mass, with a bound independent of the level.
-/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace BKQ

def levelPrimes (k j h X : ℕ) : Finset ℕ :=
  (primeWindow j X).filter fun p => oddOrder k ^ (h + 1) ∣ p - 1

theorem levelPrimes_sum (k j h X : ℕ) (f : ℕ → ℂ) :
    (∑ p ∈ primeWindow j X, (levelTest k h p : ℂ) * f p) =
      ∑ p ∈ levelPrimes k j h X, f p := by
  unfold levelPrimes
  symm
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : oddOrder k ^ (h + 1) ∣ p - 1 <;> simp [levelTest, hp]

/-- A finite estimate valid even when the selected level is empty. -/
theorem levelPrimes_card_le (k j h X : ℕ) :
    ((levelPrimes k j h X).card : ℝ) ≤ 2 * pairMass k j X := by
  have hsub : levelPrimes k j h X ⊆ primeWindow j X :=
    Finset.filter_subset _ _
  have hmass : (∑ _p ∈ levelPrimes k j h X, (1 / 2 : ℝ)) ≤ pairMass k j X := by
    calc
      _ ≤ ∑ p ∈ levelPrimes k j h X, primeWeight k p := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hw, hd⟩ := Finset.mem_filter.mp hp
        have hprime : Nat.Prime p := (Finset.mem_filter.mp hw).2.1
        rw [pow_succ] at hd
        exact primeWeight_ge_half k p hprime.one_lt ((dvd_mul_left _ _).trans hd)
      _ ≤ pairMass k j X := by
        unfold pairMass
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => primeWeight_nonneg k p)
  rw [Finset.sum_const, nsmul_eq_mul] at hmass
  linarith only [hmass]

/-- No asymptotic formula for the proportion of primes in the level is needed. -/
theorem level_tendsto (k j h : ℕ) (f : ℕ → ℂ)
    (hf : Tendsto (fun X => (∑ p ∈ levelPrimes k j h X, f p) /
      ((levelPrimes k j h X).card : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun X => (∑ p ∈ primeWindow j X, (levelTest k h p : ℂ) * f p) /
      (pairMass k j X : ℂ)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [pairMass_eventually_pos k j,
    Metric.tendsto_nhds.mp hf (ε / 2) (half_pos hε)] with X hm hx
  rw [dist_zero_right, levelPrimes_sum, norm_div, Complex.norm_of_nonneg hm.le]
  by_cases he : (levelPrimes k j h X).card = 0
  · rw [Finset.card_eq_zero.mp he, Finset.sum_empty, norm_zero, zero_div]
    exact hε
  · have hc : (0 : ℝ) < ((levelPrimes k j h X).card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero he
    rw [dist_zero_right, norm_div, Complex.norm_natCast] at hx
    apply (div_lt_iff₀ hm).mpr
    calc
      _ < ε / 2 * ((levelPrimes k j h X).card : ℝ) := (div_lt_iff₀ hc).mp hx
      _ ≤ ε / 2 * (2 * pairMass k j X) :=
        mul_le_mul_of_nonneg_left (levelPrimes_card_le k j h X) (half_pos hε).le
      _ = ε * pairMass k j X := by ring

end BKQ
end
