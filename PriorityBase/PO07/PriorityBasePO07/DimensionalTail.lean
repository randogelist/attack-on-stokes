import Mathlib
import QuasiFeffermanB.GoodTime

/-! A uniform restart bound from finite-prefix dissipation estimates.
The path class, window costs, and continuation law are supplied by the
particular domain and dimension. -/

open MeasureTheory
open scoped BigOperators

namespace PriorityBase.QFB

/-- The first whole window count guaranteed to exceed the budget ratio. -/
noncomputable def windowCutoff (budget threshold : ℝ) : ℕ :=
  Nat.floor (budget / threshold) + 1

/-- A common dissipation budget forces a low-cost window before a cutoff
chosen independently of the trajectory. Once the local restart theorem
propagates the conclusions from that window, every later restart qualifies. -/
theorem uniform_tail_of_window_budget
    {Trajectory : Type*}
    (IsPath : Trajectory → Prop)
    (Restart : Trajectory → ℝ → Prop)
    (cost : Trajectory → ℕ → ℝ)
    (budget threshold : ℝ)
    (hthreshold : 0 < threshold)
    (hexists : ∃ u, IsPath u)
    (hbudget : ∀ u, IsPath u → ∀ n : ℕ, (∑ i : Fin n, cost u i.val) ≤ budget)
    (hcontinue : ∀ u, IsPath u → ∀ i : ℕ, cost u i < threshold →
      ∀ t : ℝ, ((i + 1 : ℕ) : ℝ) < t → Restart u t) :
    (∃ u, IsPath u) ∧
      ∀ u, IsPath u → ∀ t : ℝ,
        (windowCutoff budget threshold : ℝ) < t → Restart u t := by
  let n := windowCutoff budget threshold
  have hn : budget / threshold < (n : ℝ) := by
    simpa [n, windowCutoff] using Nat.lt_floor_add_one (budget / threshold)
  have htotal : budget < (n : ℝ) * threshold :=
    (div_lt_iff₀ hthreshold).mp hn
  refine ⟨hexists, ?_⟩
  intro u hu t ht
  have hsum : (∑ i : Fin n, cost u i.val) < ∑ _ : Fin n, threshold := by
    simpa using (hbudget u hu n).trans_lt htotal
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt hsum
  have htime : ((i.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt i.isLt
  exact hcontinue u hu i.val hi t (htime.trans_lt ht)

/-- A strict integral budget picks a time before the common cutoff in the
full-measure set of genuine restart traces. A domain-specific continuation
lemma then applies to the same path at every strictly later restart. -/
theorem uniform_tail_of_integral_budget
    {Trajectory : Type*}
    (IsPath : Trajectory → Prop)
    (Good Restart : Trajectory → ℝ → Prop)
    (cost : Trajectory → ℝ → ℝ)
    {cutoff threshold : ℝ}
    (hcutoff : 0 < cutoff)
    (hthreshold : 0 ≤ threshold)
    (hexists : ∃ u, IsPath u)
    (hbudget : ∀ u, IsPath u →
      MeasureTheory.Integrable (cost u) (QuasiFeffermanB.criticalTimeMeasure cutoff) ∧
      (∀ᵐ t ∂QuasiFeffermanB.criticalTimeMeasure cutoff, Good u t) ∧
      (∫ t, cost u t ∂QuasiFeffermanB.criticalTimeMeasure cutoff) < threshold * cutoff)
    (hcontinue : ∀ u, IsPath u → ∀ s : ℝ, 0 < s → Good u s → cost u s < threshold →
      ∀ t : ℝ, s < t → Restart u t) :
    (∃ u, IsPath u) ∧ ∀ u, IsPath u → ∀ t : ℝ, cutoff < t → Restart u t := by
  refine ⟨hexists, ?_⟩
  intro u hu t ht
  obtain ⟨hint, hgood, hsmall⟩ := hbudget u hu
  obtain ⟨s, hs0, hs, htrace, hcost⟩ :=
    QuasiFeffermanB.exists_good_time_of_integral_lt hcutoff hthreshold hint hgood hsmall
  exact hcontinue u hu s hs0 htrace hcost t (hs.trans ht)

/-- Convert a nonnegative integral budget into a strict mean-value cutoff.
A positive slack also gives a positive restart window at zero budget. -/
noncomputable def integralCutoff (budget threshold slack : ℝ) : ℝ :=
  (budget + slack) / threshold

/-- An upper bound on the integral, shared by every path from the datum,
gives the same explicit cutoff for all paths. The trace condition and the
continuation law remain those of the particular domain and dimension. -/
theorem uniform_tail_of_bounded_integral
    {Trajectory : Type*}
    (IsPath : Trajectory → Prop)
    (Good Restart : Trajectory → ℝ → Prop)
    (cost : Trajectory → ℝ → ℝ)
    {budget threshold slack : ℝ}
    (hbudget_nonneg : 0 ≤ budget) (hthreshold : 0 < threshold) (hslack : 0 < slack)
    (hexists : ∃ u, IsPath u)
    (hintegral : let T := integralCutoff budget threshold slack
      ∀ u, IsPath u →
        Integrable (cost u) (QuasiFeffermanB.criticalTimeMeasure T) ∧
        (∀ᵐ t ∂QuasiFeffermanB.criticalTimeMeasure T, Good u t) ∧
        (∫ t, cost u t ∂QuasiFeffermanB.criticalTimeMeasure T) ≤ budget)
    (hcontinue : ∀ u, IsPath u → ∀ s : ℝ, 0 < s → Good u s → cost u s < threshold →
      ∀ t : ℝ, s < t → Restart u t) :
    (∃ u, IsPath u) ∧ ∀ u, IsPath u → ∀ t : ℝ,
      integralCutoff budget threshold slack < t → Restart u t := by
  let T := integralCutoff budget threshold slack
  have hT : 0 < T := div_pos (add_pos_of_nonneg_of_pos hbudget_nonneg hslack) hthreshold
  have hstrict : budget < threshold * T := by
    calc
      budget < budget + slack := lt_add_of_pos_right budget hslack
      _ = threshold * T := by
        dsimp [T, integralCutoff]
        field_simp
  apply uniform_tail_of_integral_budget IsPath Good Restart cost hT hthreshold.le hexists ?_ hcontinue
  intro u hu
  obtain ⟨hint, hgood, hbound⟩ := hintegral u hu
  exact ⟨hint, hgood, hbound.trans_lt hstrict⟩

end PriorityBase.QFB
