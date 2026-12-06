import Frontdoor.VariableTailEdge
import Frontdoor.Certificates
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Perfect

/-!
# FRONTDOOR: compactness and perfectness from the actual digit series

The admissible streams form a compact product of finite natural intervals.
The common summable majorant `1 / denom b n` makes the actual value map
continuous on that product. Changing a single digit by one preserves
admissibility and changes the value by exactly one inverse denominator.
Such changes at sufficiently late coordinates show that no point is isolated.

No coding injectivity or project research axiom is used. The topology
statements hold for every real parameter when `2 ≤ b`; their certificate
specializes them to the public parameter interval. Static source candidate;
native verification remains a separate evidence gate.
-/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace NumberTheory.Frontdoor

private theorem topology_inverse_summable (b : ℕ) (hb : 2 ≤ b) :
    Summable (fun n : ℕ => 1 / (denom b n : ℝ)) := by
  simpa only [Real.rpow_neg_one, one_div] using
    summable_denom_rpow_neg b hb 1 (by norm_num)

/-- Compactness of the original set of natural-valued admissible streams. -/
theorem isCompact_admissible (b : ℕ) (s : ℝ) :
    IsCompact {c : ℕ → ℕ | Admissible b s c} := by
  change IsCompact {c : ℕ → ℕ | ∀ n : ℕ, c n ∈ Set.Icc 1 (alphabet b s n)}
  exact isCompact_pi_infinite (fun n => (Set.finite_Icc 1 (alphabet b s n)).isCompact)

theorem continuous_variableTerm (b n : ℕ) :
    Continuous (fun c : ℕ → ℕ => variableTerm b c n) := by
  change Continuous (fun c : ℕ → ℕ => (c n : ℝ) / (denom b (n + 1) : ℝ))
  exact (continuous_of_discreteTopology :
    Continuous (fun k : ℕ => (k : ℝ) / (denom b (n + 1) : ℝ))).comp
      (continuous_apply n)

/-- The Weierstrass comparison is uniform over all admissible streams. -/
theorem continuousOn_value_of_variable_tail (b : ℕ) (hb : 2 ≤ b) (s : ℝ) :
    ContinuousOn (value b) {c : ℕ → ℕ | Admissible b s c} := by
  have hseries : ContinuousOn
      (fun c : ℕ → ℕ => ∑' n : ℕ, variableTerm b c n)
      {c : ℕ → ℕ | Admissible b s c} := by
    apply continuousOn_tsum
      (fun n => (continuous_variableTerm b n).continuousOn)
      (topology_inverse_summable b hb)
    intro n c hc
    rw [Real.norm_eq_abs, abs_of_nonneg (variableTerm_nonneg b c n)]
    exact variableTerm_le_inv_denom b s c hc n
  change ContinuousOn
    (fun c : ℕ → ℕ => (seed b : ℝ) / (denom b 0 : ℝ) +
      ∑' n : ℕ, variableTerm b c n)
    {c : ℕ → ℕ | Admissible b s c}
  exact continuousOn_const.add hseries

theorem compact_H_of_variable_tail (b : ℕ) (hb : 2 ≤ b) (s : ℝ) :
    IsCompact (H b s) := by
  exact (isCompact_admissible b s).image_of_continuousOn
    (continuousOn_value_of_variable_tail b hb s)

/-- A finite update of a convergent code has an exact value difference. -/
theorem value_update_of_summable (b : ℕ) (c : ℕ → ℕ)
    (hc : Summable (variableTerm b c)) (n d : ℕ) :
    value b (Function.update c n d) = value b c +
      ((d : ℝ) - (c n : ℝ)) / (denom b (n + 1) : ℝ) := by
  have hupdate : variableTerm b (Function.update c n d) =
      Function.update (variableTerm b c) n ((d : ℝ) / (denom b (n + 1) : ℝ)) := by
    funext j
    by_cases hj : j = n
    · subst j
      simp [variableTerm]
    · simp [variableTerm, Function.update_of_ne hj, hj]
  change (seed b : ℝ) / (denom b 0 : ℝ) +
      (∑' j : ℕ, variableTerm b (Function.update c n d) j) =
    ((seed b : ℝ) / (denom b 0 : ℝ) + ∑' j : ℕ, variableTerm b c j) +
      ((d : ℝ) - (c n : ℝ)) / (denom b (n + 1) : ℝ)
  rw [hupdate, (hc.hasSum.update n ((d : ℝ) / (denom b (n + 1) : ℝ))).tsum_eq]
  unfold variableTerm
  ring

private def topologyAdjacentDigit (m : ℕ) : ℕ :=
  if m = 1 then 2 else m - 1

private theorem topologyAdjacentDigit_bounds (m M : ℕ)
    (hm : 1 ≤ m) (hmM : m ≤ M) (hM : 2 ≤ M) :
    1 ≤ topologyAdjacentDigit m ∧ topologyAdjacentDigit m ≤ M := by
  unfold topologyAdjacentDigit
  split_ifs with h
  · exact ⟨by decide, hM⟩
  · constructor <;> omega

private theorem topologyAdjacentDigit_abs_sub (m : ℕ) (hm : 1 ≤ m) :
    |(topologyAdjacentDigit m : ℝ) - (m : ℝ)| = 1 := by
  unfold topologyAdjacentDigit
  split_ifs with h
  · subst m
    norm_num
  · rw [Nat.cast_sub hm, Nat.cast_one]
    have heq : ((m : ℝ) - 1) - (m : ℝ) = -1 := by ring
    rw [heq]
    norm_num

private def topologyPerturb (c : ℕ → ℕ) (n : ℕ) : ℕ → ℕ :=
  Function.update c n (topologyAdjacentDigit (c n))

private theorem topologyPerturb_admissible
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (c : ℕ → ℕ)
    (hc : Admissible b s c) (n : ℕ) :
    Admissible b s (topologyPerturb c n) := by
  intro j
  by_cases hj : j = n
  · subst j
    simpa only [topologyPerturb, Function.update_self] using
      topologyAdjacentDigit_bounds (c n) (alphabet b s n) (hc n).1 (hc n).2
        (alphabet_ge_two_of_cutoff b s n (cubic_cutoff b hb n))
  · simpa only [topologyPerturb, Function.update_of_ne hj] using hc j

private theorem topologyPerturb_dist
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (c : ℕ → ℕ)
    (hc : Admissible b s c) (n : ℕ) :
    dist (value b (topologyPerturb c n)) (value b c) =
      1 / (denom b (n + 1) : ℝ) := by
  rw [dist_eq_norm, Real.norm_eq_abs]
  change |value b (Function.update c n (topologyAdjacentDigit (c n))) - value b c| =
    1 / (denom b (n + 1) : ℝ)
  rw [value_update_of_summable b c (variable_series_summable b hb s c hc)
      n (topologyAdjacentDigit (c n)), add_sub_cancel_left,
    abs_div, topologyAdjacentDigit_abs_sub (c n) (hc n).1,
    abs_of_pos (denom_cast_positive b (n + 1))]

/-- Compactness gives closedness; single-coordinate changes give the
accumulation point at every represented value, without coding injectivity. -/
theorem perfect_H_of_variable_tail (b : ℕ) (hb : 2 ≤ b) (s : ℝ) :
    Perfect (H b s) := by
  refine ⟨(compact_H_of_variable_tail b hb s).isClosed, ?_⟩
  apply preperfect_iff_nhds.2
  intro x hx U hU
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hshift : Summable (fun n : ℕ => 1 / (denom b (n + 1) : ℝ)) :=
    (summable_nat_add_iff 1).2 (topology_inverse_summable b hb)
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 / (denom b (n + 1) : ℝ) < ε :=
    (tendsto_order.1 hshift.tendsto_atTop_zero).2 ε hε
  obtain ⟨n, hn⟩ := hsmall.exists
  let d : ℕ → ℕ := topologyPerturb c n
  have hd : Admissible b s d := topologyPerturb_admissible b hb s c hc n
  have hdist : dist (value b d) (value b c) = 1 / (denom b (n + 1) : ℝ) :=
    topologyPerturb_dist b hb s c hc n
  refine ⟨value b d, ⟨?_, ?_⟩, ?_⟩
  · apply hball
    change dist (value b d) (value b c) < ε
    rw [hdist]
    exact hn
  · exact ⟨d, hd, rfl⟩
  · apply dist_pos.mp
    rw [hdist]
    exact div_pos (by norm_num) (denom_cast_positive b (n + 1))

/-- The concrete topology certificate has no project research premise. -/
theorem topologyCertificate_of_variable_tail (b : ℕ) (hb : 2 ≤ b) :
    TopologyCertificate b := by
  constructor
  · intro s _ _
    exact compact_H_of_variable_tail b hb s
  · intro s _ _
    exact perfect_H_of_variable_tail b hb s

end NumberTheory.Frontdoor
