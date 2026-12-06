import Frontdoor.CubicLogErrorEdge
import Frontdoor.RoundingErrorEdge
import Frontdoor.ScaleBalanceEdge
import Frontdoor.ConcreteSystem

/-!
# Concrete FRONTDOOR critical balance

All three logarithmic errors have summable majorants for interior parameters.
Their exact count identity gives the count-power comparison. Eventual
interior clipping supplies the width-power comparison. The exponent identity
then cancels the scale powers in the actual cylinder quantity.

No scale-balance, clipping, or error-summability hypothesis remains in the
theorem below. Its proof invokes neither of the two project research axioms.
Static source candidate; native verification is pending.
-/

namespace NumberTheory.Frontdoor

theorem concrete_critical_balance (b : ℕ) (hb : 2 ≤ b) (s : ℝ)
    (hs : 0 < s) (ht : s < 1) :
    General.CriticalBalance (cubicSystem b s) s := by
  obtain ⟨cN, CN, nN, hcN, hCN, hcounts⟩ :=
    prefixCount_eventual_power_bounds_of_summable_errors b hb s
      (summable_cubicLogError b hb)
      (summable_weightLogError b hb s hs ht)
      (summable_digitLogError b hb s hs ht)
  obtain ⟨nD, hwidths⟩ := eventual_coverWidth_power_bounds b hb s hs ht
  have hcounts' : ∀ n : ℕ, max nN nD ≤ n →
      cN * (denom b n : ℝ) ^ (1 - exponent s / 2) ≤ (prefixCount b s n : ℝ) ∧
      (prefixCount b s n : ℝ) ≤
        CN * (denom b n : ℝ) ^ (1 - exponent s / 2) := by
    intro n hn
    exact hcounts n ((le_max_left nN nD).trans hn)
  have hwidths' : ∀ n : ℕ, max nN nD ≤ n →
      (1 : ℝ) * (denom b n : ℝ) ^ (-(1 + exponent s)) ≤ coverWidth b s n ∧
      coverWidth b s n ≤ (2 : ℝ) * (denom b n : ℝ) ^ (-(1 + exponent s)) := by
    intro n hn
    simpa only [one_mul] using hwidths n ((le_max_right nN nD).trans hn)
  have hbalance := critical_balance_of_power_comparisons b s hs.le
    cN CN 1 2 (max nN nD) hcN hCN (by norm_num) (by norm_num)
    hcounts' hwidths'
  simpa only [General.CriticalBalance, cubicSystem_prefixCount,
    cubicSystem_coverWidth] using hbalance

end NumberTheory.Frontdoor
