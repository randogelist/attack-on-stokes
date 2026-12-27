import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.ENNReal.Operations
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# BX45. Uniform finite budgets over compact parameter sets

The measure is fixed. At each center the event can depend on that center.
Shrinking the tolerance as the prefix grows gives continuity from below
without any inner regularity assumption on the measure.
-/

open MeasureTheory Set
open scoped ENNReal Topology

namespace MMSMQuantumExclusion

set_option autoImplicit false

variable {V : Type*} {D : Type*} [MetricSpace V] [TopologicalSpace D]

/-- Data passing the same finite prefix throughout a closed relative ball. -/
def robustPrefix (P : ℕ → V → Set D) (J : Set V) (N : ℕ) (η : ℝ) (ν : V) : Set D :=
  {a | ∀ ν' ∈ J, dist ν' ν ≤ η → a ∈ P N ν'}

theorem robustPrefix_isOpen (P : ℕ → V → Set D) (J : Set V) (hJ : IsCompact J)
    (hopen : ∀ N, IsOpen {x : V × D | x.2 ∈ P N x.1})
    (N : ℕ) (η : ℝ) (ν : V) : IsOpen (robustPrefix P J N η ν) := by
  let K := J ∩ Metric.closedBall ν η
  have hK : IsCompact K := hJ.inter_right Metric.isClosed_closedBall
  refine isOpen_iff_mem_nhds.mpr ?_
  intro a ha
  have hsub : K ×ˢ ({a} : Set D) ⊆ {x : V × D | x.2 ∈ P N x.1} := by
    rintro ⟨v, b⟩ ⟨hv, hb⟩
    change b = a at hb
    subst b
    exact ha v hv.1 (Metric.mem_closedBall.mp hv.2)
  obtain ⟨U, W, _, hW, hKU, haW, hUW⟩ :=
    generalized_tube_lemma hK isCompact_singleton (hopen N) hsub
  apply Filter.mem_of_superset (hW.mem_nhds (haW (Set.mem_singleton a)))
  intro b hb v hv hd
  have hvb : (v, b) ∈ U ×ˢ W := ⟨hKU ⟨hv, Metric.mem_closedBall.mpr hd⟩, hb⟩
  exact hUW hvb

theorem robustPrefix_measurableSet [MeasurableSpace D] [OpensMeasurableSpace D]
    (P : ℕ → V → Set D) (J : Set V) (hJ : IsCompact J)
    (hopen : ∀ N, IsOpen {x : V × D | x.2 ∈ P N x.1})
    (N : ℕ) (η : ℝ) (ν : V) : MeasurableSet (robustPrefix P J N η ν) :=
  (robustPrefix_isOpen P J hJ hopen N η ν).measurableSet

private noncomputable def budgetRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem budgetRadius_pos (n : ℕ) : 0 < budgetRadius n :=
  div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)

private theorem budgetRadius_anti : Antitone budgetRadius := by
  intro i j hij
  exact one_div_le_one_div_of_le
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg i) zero_lt_one)
    (add_le_add (Nat.cast_le.mpr hij) (le_refl 1))

private theorem robustPrefix_mono (P : ℕ → V → Set D) (J : Set V)
    (hmono : ∀ ν, Monotone (fun N => P N ν)) (ν : V)
    {i j : ℕ} (hij : i ≤ j) {s t : ℝ} (hts : t ≤ s) :
    robustPrefix P J i s ν ⊆ robustPrefix P J j t ν := by
  intro a ha v hv hd
  exact hmono v hij (ha v hv (hd.trans hts))

/-- A strict hit at the center eventually persists over a shrinking ball. -/
private theorem prefix_subset_robust_union (P : ℕ → V → Set D) (J : Set V)
    (hmono : ∀ ν, Monotone (fun N => P N ν))
    (hopen : ∀ N, IsOpen {x : V × D | x.2 ∈ P N x.1}) (ν : V) :
    (⋃ k, P k ν) ⊆ ⋃ n, robustPrefix P J n (budgetRadius n) ν := by
  intro a ha
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha
  have hc : Continuous (fun v : V => (v, a)) := continuous_id.prodMk continuous_const
  have hsection : IsOpen {v : V | a ∈ P k v} := (hopen k).preimage hc
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hsection ν hk
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine Set.mem_iUnion.mpr ⟨max k n, ?_⟩
  intro v _ hd
  have hd' : dist v ν < δ :=
    lt_of_le_of_lt (hd.trans (budgetRadius_anti (le_max_right k n))) hn
  exact hmono v (le_max_left k n) (hball (Metric.mem_ball.mpr hd'))

variable [MeasurableSpace D]

/-- A single budget and a positive tolerance work uniformly on the compact set.
No intersection of full-measure events over all parameters is taken. -/
theorem compact_budget (μ : Measure D) [IsProbabilityMeasure μ]
    (P : ℕ → V → Set D) (J : Set V) (hJ : IsCompact J)
    (hmono : ∀ ν, Monotone (fun N => P N ν))
    (hopen : ∀ N, IsOpen {x : V × D | x.2 ∈ P N x.1})
    (hfull : ∀ ν ∈ J, μ (⋃ N, P N ν) = 1)
    (r : ℝ≥0∞) (hr : r < 1) :
    ∃ (N : ℕ) (η : ℝ), 0 < η ∧ r < ⨅ ν ∈ J, μ (robustPrefix P J N η ν) := by
  obtain ⟨s, hrs, hs⟩ := exists_between hr
  let F : ℕ → Set V := fun n =>
    {v | s < μ (robustPrefix P J n (budgetRadius n / 2) v)}
  have hinc : Monotone (fun n => interior (F n)) := by
    intro i j hij
    apply interior_mono
    intro v hv
    have hrad : budgetRadius j / 2 ≤ budgetRadius i / 2 :=
      div_le_div_of_nonneg_right (budgetRadius_anti hij) zero_le_two
    exact lt_of_lt_of_le hv (measure_mono (robustPrefix_mono P J hmono v hij hrad))
  have hcover : J ⊆ ⋃ n, interior (F n) := by
    intro ν hν
    let A : ℕ → Set D := fun n => robustPrefix P J n (budgetRadius n) ν
    have hA : Monotone A := by
      intro i j hij
      exact robustPrefix_mono P J hmono ν hij (budgetRadius_anti hij)
    have hmass : s < μ (⋃ n, A n) := by
      calc
        s < 1 := hs
        _ = μ (⋃ k, P k ν) := (hfull ν hν).symm
        _ ≤ μ (⋃ n, A n) :=
          measure_mono (prefix_subset_robust_union P J hmono hopen ν)
    rw [hA.measure_iUnion] at hmass
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hmass
    refine Set.mem_iUnion.mpr ⟨n, mem_interior_iff_mem_nhds.mpr ?_⟩
    apply Filter.mem_of_superset (Metric.ball_mem_nhds ν (half_pos (budgetRadius_pos n)))
    intro v hv
    have hsub : A n ⊆ robustPrefix P J n (budgetRadius n / 2) v := by
      intro a ha w hw hd
      apply ha w hw
      calc
        dist w ν ≤ dist w v + dist v ν := dist_triangle _ _ _
        _ ≤ budgetRadius n / 2 + budgetRadius n / 2 :=
          add_le_add hd (Metric.mem_ball.mp hv).le
        _ = budgetRadius n := add_halves _
    exact lt_of_lt_of_le hn (measure_mono hsub)
  obtain ⟨N, hN⟩ := hJ.elim_directed_cover (fun n => interior (F n))
    (fun _ => isOpen_interior) hcover hinc.directed_le
  refine ⟨N, budgetRadius N / 2, half_pos (budgetRadius_pos N), lt_of_lt_of_le hrs ?_⟩
  refine le_iInf fun ν => le_iInf fun hν => ?_
  have hν' : ν ∈ F N := interior_subset (hN hν)
  exact le_of_lt hν'

/-- BX45 in the error-tolerance form of equation (102). -/
theorem compact_budget_eps (μ : Measure D) [IsProbabilityMeasure μ]
    (P : ℕ → V → Set D) (J : Set V) (hJ : IsCompact J)
    (hmono : ∀ ν, Monotone (fun N => P N ν))
    (hopen : ∀ N, IsOpen {x : V × D | x.2 ∈ P N x.1})
    (hfull : ∀ ν ∈ J, μ (⋃ N, P N ν) = 1)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ (N : ℕ) (η : ℝ), 0 < η ∧ 1 - ε < ⨅ ν ∈ J, μ (robustPrefix P J N η ν) :=
  compact_budget μ P J hJ hmono hopen hfull (1 - ε)
    (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hε.ne')

end MMSMQuantumExclusion
