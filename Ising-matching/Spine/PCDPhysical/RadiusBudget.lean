import Spine.PCDPhysical.InfiniteEvent
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Constructive PC31 finite-radius count, exact tail events and pathwise escape. -/
namespace IsingMatching.PC31Physical
open Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable def pc31PrefixCount (n : ℕ) (ω : Configuration) : ℕ := by
  classical
  exact ((Finset.range n).filter (fun j => ω ∈ oneArm (j+1))).card

noncomputable def pc31PrefixBudget (n : ℕ) (ω : Configuration) : ℝ≥0∞ :=
  (pc31PrefixCount n ω : ℝ≥0∞)

noncomputable def pc31RadiusBudget (ω : Configuration) : ℝ≥0∞ :=
  ⨆ n, pc31PrefixBudget n ω

theorem PC31_PREFIX_COUNT_LE (n : ℕ) (ω : Configuration) :
    pc31PrefixCount n ω ≤ n := by
  classical
  unfold pc31PrefixCount
  simpa only [Finset.card_range] using
    Finset.card_le_card (Finset.filter_subset (fun j => ω ∈ oneArm (j+1)) (Finset.range n))

theorem PC31_PREFIX_COUNT_GT (n M : ℕ) (ω : Configuration) :
    M < pc31PrefixCount n ω ↔ M < n ∧ ω ∈ oneArm (M+1) := by
  classical
  constructor
  · intro hm
    refine ⟨hm.trans_le (PC31_PREFIX_COUNT_LE n ω), ?_⟩
    by_contra hn
    have hsub : (Finset.range n).filter (fun j => ω ∈ oneArm (j+1)) ⊆
        Finset.range M := by
      intro j hj
      apply Finset.mem_range.mpr
      by_contra hjM
      have hMJ : M ≤ j := Nat.le_of_not_gt hjM
      exact hn (PCD_BOUNDARY_EVENTS_ANTITONE (Nat.succ_le_succ hMJ)
        (Finset.mem_filter.mp hj).2)
    have hcard : pc31PrefixCount n ω ≤ M := by
      simpa only [pc31PrefixCount, Finset.card_range] using Finset.card_le_card hsub
    omega
  · rintro ⟨hm,ha⟩
    have hsub : Finset.range (M+1) ⊆
        (Finset.range n).filter (fun j => ω ∈ oneArm (j+1)) := by
      intro j hj
      have hjM := Finset.mem_range.mp hj
      have hjn : j < n := by omega
      have hJM : j ≤ M := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjn,
        PCD_BOUNDARY_EVENTS_ANTITONE (Nat.succ_le_succ hJM) ha⟩
    have hcard : M+1 ≤ pc31PrefixCount n ω := by
      simpa only [pc31PrefixCount, Finset.card_range] using Finset.card_le_card hsub
    omega

theorem PC31_PREFIX_BUDGET_GT (n M : ℕ) (ω : Configuration) :
    (M : ℝ≥0∞) < pc31PrefixBudget n ω ↔ M < n ∧ ω ∈ oneArm (M+1) := by
  unfold pc31PrefixBudget
  rw [← PC31_PREFIX_COUNT_GT n M ω]
  exact_mod_cast (Iff.rfl : M < pc31PrefixCount n ω ↔ M < pc31PrefixCount n ω)

theorem PC31_PREFIX_TAIL_EVENT (n M : ℕ) (hn : M < n) :
    {ω | (M : ℝ≥0∞) < pc31PrefixBudget n ω} = oneArm (M+1) := by
  apply Set.ext
  intro ω
  change (M : ℝ≥0∞) < pc31PrefixBudget n ω ↔ ω ∈ oneArm (M+1)
  rw [PC31_PREFIX_BUDGET_GT]
  exact and_iff_right hn

theorem PC31_PREFIX_COUNT_ALL (ω : Configuration)
    (h : ∀ j, ω ∈ oneArm (j+1)) (n : ℕ) :
    pc31PrefixCount n ω = n := by
  classical
  unfold pc31PrefixCount
  have he : (Finset.range n).filter (fun j => ω ∈ oneArm (j+1)) = Finset.range n :=
    Finset.filter_eq_self.mpr (fun j _ => h j)
  rw [he, Finset.card_range]

theorem PC31_RADIUS_BUDGET_TOP :
    {ω | pc31RadiusBudget ω = ∞} = infiniteOrigin := by
  rw [PCD_ORIGIN_INFINITE_EQ_IINTER]
  apply Set.ext
  intro ω
  change pc31RadiusBudget ω = ∞ ↔ ω ∈ ⋂ n : ℕ, oneArm (n+1)
  rw [Set.mem_iInter]
  constructor
  · intro h n
    by_contra hn
    have hbound : ∀ j, pc31PrefixBudget j ω ≤ (n : ℝ≥0∞) := by
      intro j
      apply le_of_not_gt
      intro hj
      exact hn ((PC31_PREFIX_BUDGET_GT j n ω).mp hj).2
    have hb : pc31RadiusBudget ω ≤ (n : ℝ≥0∞) := iSup_le hbound
    rw [h] at hb
    exact (not_le_of_gt (ENNReal.natCast_lt_top n)) hb
  · intro h
    have hf : (fun n => pc31PrefixBudget n ω) = (fun n : ℕ => (n : ℝ≥0∞)) := by
      funext n
      simp only [pc31PrefixBudget, PC31_PREFIX_COUNT_ALL ω h n]
    unfold pc31RadiusBudget
    rw [hf]
    exact ENNReal.iSup_natCast

theorem PC31_RADIUS_ESCAPE (ω : Configuration)
    (h : pc31RadiusBudget ω = ∞) :
    Tendsto (fun n => pc31PrefixBudget n ω) atTop (𝓝 ∞) := by
  have hi : ω ∈ infiniteOrigin := by
    rw [← PC31_RADIUS_BUDGET_TOP]
    exact h
  rw [PCD_ORIGIN_INFINITE_EQ_IINTER] at hi
  have ha := Set.mem_iInter.mp hi
  have hf : (fun n => pc31PrefixBudget n ω) = (fun n : ℕ => (n : ℝ≥0∞)) := by
    funext n
    simp only [pc31PrefixBudget, PC31_PREFIX_COUNT_ALL ω ha n]
  rw [hf]
  exact ENNReal.tendsto_nat_nhds_top


end IsingMatching.PC31Physical
