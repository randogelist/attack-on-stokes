import BTierLeanTreeMirror.MMSM.PrefixTightness
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

/-! Independent, constructive specialization of the shared T3 receiver
to a decreasing sequence of events. No PC31 geometry or NSE solution is
imported. The finite budget is an explicit cardinality. -/
namespace IsingMatching.NSET3Prefix
open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {Ω : Type*}

noncomputable def prefixCount (H : ℕ → Set Ω) (n : ℕ) (ω : Ω) : ℕ := by
  classical
  exact ((Finset.range n).filter (fun j => ω ∈ H j)).card

noncomputable def prefixBudget (H : ℕ → Set Ω) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (prefixCount H n ω : ℝ≥0∞)

noncomputable def radiusBudget (H : ℕ → Set Ω) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n, prefixBudget H n ω

theorem prefixCount_le (H : ℕ → Set Ω) (n : ℕ) (ω : Ω) :
    prefixCount H n ω ≤ n := by
  classical
  unfold prefixCount
  simpa only [Finset.card_range] using
    Finset.card_le_card (Finset.filter_subset (fun j => ω ∈ H j) (Finset.range n))

theorem prefixCount_gt (H : ℕ → Set Ω) (hH : Antitone H) (n M : ℕ) (ω : Ω) :
    M < prefixCount H n ω ↔ M < n ∧ ω ∈ H M := by
  classical
  constructor
  · intro hm
    refine ⟨hm.trans_le (prefixCount_le H n ω), ?_⟩
    by_contra hn
    have hsub : (Finset.range n).filter (fun j => ω ∈ H j) ⊆ Finset.range M := by
      intro j hj
      apply Finset.mem_range.mpr
      by_contra hjM
      have hMJ : M ≤ j := Nat.le_of_not_gt hjM
      exact hn (hH hMJ (Finset.mem_filter.mp hj).2)
    have hcard : prefixCount H n ω ≤ M := by
      simpa only [prefixCount, Finset.card_range] using Finset.card_le_card hsub
    omega
  · rintro ⟨hm,ha⟩
    have hsub : Finset.range (M+1) ⊆
        (Finset.range n).filter (fun j => ω ∈ H j) := by
      intro j hj
      have hjM := Finset.mem_range.mp hj
      have hjn : j < n := by omega
      have hJM : j ≤ M := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjn, hH hJM ha⟩
    have hcard : M+1 ≤ prefixCount H n ω := by
      simpa only [prefixCount, Finset.card_range] using Finset.card_le_card hsub
    omega

theorem prefixBudget_gt (H : ℕ → Set Ω) (hH : Antitone H) (n M : ℕ) (ω : Ω) :
    (M : ℝ≥0∞) < prefixBudget H n ω ↔ M < n ∧ ω ∈ H M := by
  unfold prefixBudget
  rw [← prefixCount_gt H hH n M ω]
  exact_mod_cast (Iff.rfl : M < prefixCount H n ω ↔ M < prefixCount H n ω)

theorem prefixTailEvent (H : ℕ → Set Ω) (hH : Antitone H) (n M : ℕ) (hn : M < n) :
    {ω | (M : ℝ≥0∞) < prefixBudget H n ω} = H M := by
  apply Set.ext
  intro ω
  change (M : ℝ≥0∞) < prefixBudget H n ω ↔ ω ∈ H M
  rw [prefixBudget_gt H hH]
  exact and_iff_right hn

theorem prefixCount_all (H : ℕ → Set Ω) (ω : Ω)
    (h : ∀ j, ω ∈ H j) (n : ℕ) : prefixCount H n ω = n := by
  classical
  unfold prefixCount
  have he : (Finset.range n).filter (fun j => ω ∈ H j) = Finset.range n :=
    Finset.filter_eq_self.mpr (fun j _ => h j)
  rw [he, Finset.card_range]

theorem budgetTop_eq_iInter (H : ℕ → Set Ω) (hH : Antitone H) :
    {ω | radiusBudget H ω = ∞} = ⋂ n : ℕ, H n := by
  apply Set.ext
  intro ω
  change radiusBudget H ω = ∞ ↔ ω ∈ ⋂ n : ℕ, H n
  rw [Set.mem_iInter]
  constructor
  · intro h n
    by_contra hn
    have hbound : ∀ j, prefixBudget H j ω ≤ (n : ℝ≥0∞) := by
      intro j
      apply le_of_not_gt
      intro hj
      exact hn ((prefixBudget_gt H hH j n ω).mp hj).2
    have hb : radiusBudget H ω ≤ (n : ℝ≥0∞) := iSup_le hbound
    rw [h] at hb
    exact (not_le_of_gt (ENNReal.natCast_lt_top n)) hb
  · intro h
    have hf : (fun n => prefixBudget H n ω) = (fun n : ℕ => (n : ℝ≥0∞)) := by
      funext n
      simp only [prefixBudget, prefixCount_all H ω h n]
    unfold radiusBudget
    rw [hf]
    exact ENNReal.iSup_natCast

theorem radiusEscape (H : ℕ → Set Ω) (hH : Antitone H) (ω : Ω)
    (h : radiusBudget H ω = ∞) :
    Tendsto (fun n => prefixBudget H n ω) atTop (𝓝 ∞) := by
  have hi : ω ∈ ⋂ n : ℕ, H n := by
    rw [← budgetTop_eq_iInter H hH]
    exact h
  have ha := Set.mem_iInter.mp hi
  have hf : (fun n => prefixBudget H n ω) = (fun n : ℕ => (n : ℝ≥0∞)) := by
    funext n
    simp only [prefixBudget, prefixCount_all H ω ha n]
  rw [hf]
  exact ENNReal.tendsto_nat_nhds_top

/-- Apply the exact imported T3/MMSM generic prefix-tightness receiver,
constructing its below-budget and escape inputs from the decreasing events. -/
theorem NSET3_PREFIX_NULL_OF_TIGHT [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : ℕ → Set Ω) (hH : Antitone H)
    (h : BTierLeanTreeMirror.MMSM.PrefixTightness μ (prefixBudget H)) :
    μ (⋂ n : ℕ, H n) = 0 := by
  rw [← budgetTop_eq_iInter H hH]
  apply BTierLeanTreeMirror.MMSM.infiniteBudget_null_of_prefixTightness
    μ (radiusBudget H) (prefixBudget H)
  · intro n ω
    exact le_iSup (fun j => prefixBudget H j ω) n
  · exact radiusEscape H hH
  · exact h

end IsingMatching.NSET3Prefix
