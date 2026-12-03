import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Finite budget sections for a fixed probability law

This is the measure-theoretic statement SM-T10. In the periodic application, the budget
is the supremum of the spherical Galerkin actions at the datum's QFB horizon, and the
admitted set is the initial-trace image of the native global GGH representatives.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace StrongMeasureman

variable {α : Type*}

/-- Initial data whose action budget is bounded by the finite threshold M. -/
def budgetSection (K : α → ℝ≥0∞) (M : ℕ) : Set α := {a | K a ≤ M}

private theorem budgetSection_mono (K : α → ℝ≥0∞) : Monotone (budgetSection K) :=
  fun m n h a (ha : K a ≤ (m : ℝ≥0∞)) ↦ show K a ≤ (n : ℝ≥0∞) from ha.trans (Nat.cast_le.mpr h)

private theorem iUnion_budgetSection (K : α → ℝ≥0∞) :
    (⋃ M, budgetSection K M) = {a | K a < ∞} := by
  ext a
  constructor
  · intro ha
    obtain ⟨M, hM⟩ := mem_iUnion.mp ha
    exact hM.trans_lt (ENNReal.natCast_lt_top M)
  · intro ha
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (ne_of_lt ha)
    exact mem_iUnion.mpr ⟨M, hM.le⟩

variable [MeasurableSpace α]

private theorem tendsto_mass_of_increasing (μ : Measure α) [IsFiniteMeasure μ]
    {S : ℕ → Set α} (hS : Monotone S) :
    Tendsto (fun M ↦ μ.real (S M)) atTop (𝓝 (μ.real (⋃ M, S M))) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hS)

/-- The two limiting terms in the failure probability are the mass of infinite-budget
data and the mass of finite-budget data without an admitted trace. -/
theorem finiteSection_failure_identity (μ : Measure α) [IsProbabilityMeasure μ]
    (K : α → ℝ≥0∞) (hK : Measurable K) (A : Set α) (hA : MeasurableSet A)
    (hsound : A ⊆ {a | K a < ∞}) :
    Tendsto (fun M : ℕ ↦ μ.real {a | (M : ℝ≥0∞) < K a}) atTop
        (𝓝 (μ.real {a | K a = ∞})) ∧
    Tendsto (fun M ↦ μ.real (budgetSection K M \ A)) atTop
        (𝓝 (μ.real ({a | K a < ∞} \ A))) ∧
    μ.real Aᶜ = μ.real {a | K a = ∞} + μ.real ({a | K a < ∞} \ A) := by
  let F : Set α := {a | K a < ∞}
  have hF : MeasurableSet F := measurableSet_lt hK measurable_const
  have hc : Fᶜ = {a | K a = ∞} := by ext a; simp [F]
  have hS (M : ℕ) : MeasurableSet (budgetSection K M) :=
    measurableSet_le hK measurable_const
  have ht := tendsto_mass_of_increasing μ (budgetSection_mono K)
  rw [iUnion_budgetSection] at ht
  constructor
  · have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
    have hcM (M : ℕ) : {a | (M : ℝ≥0∞) < K a} = (budgetSection K M)ᶜ := by
      ext a; simp [budgetSection]
    simpa only [hcM, ← hc, measureReal_compl (hS _), measureReal_compl hF,
      probReal_univ, F] using hlim
  constructor
  · have hm : Monotone (fun M ↦ budgetSection K M \ A) :=
      fun _ _ hij _ hx ↦ ⟨budgetSection_mono K hij hx.1, hx.2⟩
    simpa only [← iUnion_sdiff, iUnion_budgetSection] using tendsto_mass_of_increasing μ hm
  · rw [← hc, measureReal_compl hF, measureReal_compl hA, measureReal_sdiff hsound hA,
      probReal_univ]
    exact (sub_add_sub_cancel _ _ _).symm

/-- Almost-sure native admission is equivalent to covering arbitrarily close to unit
probability by admitted data on a single positive finite budget section. -/
theorem admission_iff_finiteSection_coverage (μ : Measure α) [IsProbabilityMeasure μ]
    (K : α → ℝ≥0∞) (A : Set α) (hsound : A ⊆ {a | K a < ∞}) :
    μ A = 1 ↔ ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 0 < M ∧ 1 - ε ≤ μ.real (budgetSection K M ∩ A) := by
  have hm : Monotone (fun M ↦ budgetSection K M ∩ A) :=
    fun _ _ hij _ hx ↦ ⟨budgetSection_mono K hij hx.1, hx.2⟩
  have hu : (⋃ M, budgetSection K M ∩ A) = A := by
    rw [← iUnion_inter, iUnion_budgetSection, inter_eq_right.mpr hsound]
  have hlim := tendsto_mass_of_increasing μ hm
  rw [hu] at hlim
  rw [← ENNReal.toReal_eq_one_iff]
  change μ.real A = 1 ↔ _
  constructor
  · intro h ε hε
    rw [h] at hlim
    have hev := hlim.eventually (eventually_gt_nhds (sub_lt_self 1 hε))
    obtain ⟨M, hM, hprob⟩ := ((eventually_gt_atTop 0).and hev).exists
    exact ⟨M, hM, hprob.le⟩
  · intro h
    apply le_antisymm measureReal_le_one
    apply le_of_not_gt
    intro hlt
    obtain ⟨r, hr, hr₁⟩ := exists_between hlt
    obtain ⟨M, _, hM⟩ := h (1 - r) (sub_pos.mpr hr₁)
    rw [sub_sub_cancel] at hM
    exact hr.not_ge (hM.trans (measureReal_mono inter_subset_right))


/-- The probability in the tail of any measurable extended budget tends to its mass at infinity. -/
theorem tendsto_budget_tail (μ : Measure α) [IsProbabilityMeasure μ]
    (K : α → ℝ≥0∞) (hK : Measurable K) :
    Tendsto (fun M : ℕ ↦ μ.real {a | (M : ℝ≥0∞) < K a}) atTop
      (𝓝 (μ.real {a | K a = ∞})) :=
  (finiteSection_failure_identity μ K hK ∅ MeasurableSet.empty (empty_subset _)).1

/-- Under one fixed law, arbitrarily high action thresholds control the probability
uniformly on all sufficiently late members of the selected subsequence. -/
def tightAlong (μ : Measure α) (B : ℕ → α → ℝ≥0∞) (φ : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ᶠ j in atTop, μ.real {a | (M : ℝ≥0∞) < B (φ j) a} ≤ ε

/-- A finite supremum almost surely gives one threshold for every cutoff, including
the early terms, under the same fixed law. -/
theorem uniform_tight_of_infiniteBudget_null
    (μ : Measure α) [IsProbabilityMeasure μ] (B : ℕ → α → ℝ≥0∞)
    (hB : ∀ n, Measurable (B n)) (hnull : μ {a | (⨆ n, B n a) = ∞} = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n, μ.real {a | (M : ℝ≥0∞) < B n a} ≤ ε := by
  let K : α → ℝ≥0∞ := fun a ↦ ⨆ n, B n a
  have hlim := tendsto_budget_tail μ K (Measurable.iSup hB)
  have hz : μ.real {a | K a = ∞} = 0 := (measureReal_eq_zero_iff).mpr hnull
  rw [hz] at hlim
  intro ε hε
  obtain ⟨M, hM⟩ := (hlim.eventually (eventually_lt_nhds hε)).exists
  refine ⟨M, fun n ↦ ?_⟩
  have hsub : {a | (M : ℝ≥0∞) < B n a} ⊆ {a | (M : ℝ≥0∞) < K a} :=
    fun a ha ↦ lt_of_lt_of_le ha (le_iSup (fun j ↦ B j a) n)
  exact (measureReal_mono hsub).trans hM.le

/-- If every infinite-budget datum eventually exceeds every threshold, a single
asymptotically tight subsequence rules out infinite budget almost surely. Conversely,
almost-sure finiteness makes even the full cutoff sequence uniformly tight. -/
theorem infiniteBudget_null_iff_exists_tight_subsequence
    (μ : Measure α) [IsProbabilityMeasure μ] (B : ℕ → α → ℝ≥0∞)
    (hB : ∀ n, Measurable (B n))
    (hescape : ∀ a, (⨆ n, B n a) = ∞ → Tendsto (fun n ↦ B n a) atTop (𝓝 ∞)) :
    μ {a | (⨆ n, B n a) = ∞} = 0 ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ tightAlong μ B φ := by
  let K : α → ℝ≥0∞ := fun a ↦ ⨆ n, B n a
  change μ {a | K a = ∞} = 0 ↔ _
  constructor
  · intro hn
    refine ⟨id, strictMono_id, fun ε hε ↦ ?_⟩
    obtain ⟨M, hM⟩ := uniform_tight_of_infiniteBudget_null μ B hB hn ε hε
    exact ⟨M, Eventually.of_forall hM⟩
  · rintro ⟨φ, hφ, htight⟩
    apply (measureReal_eq_zero_iff).mp
    apply le_antisymm _ measureReal_nonneg
    apply le_of_not_gt
    intro hpos
    obtain ⟨δ, hδ, hgap⟩ := exists_between hpos
    obtain ⟨M, hM⟩ := htight δ hδ
    let D (N : ℕ) : Set α := {a | ∀ j ≥ N, (M : ℝ≥0∞) < B (φ j) a}
    have hD : Monotone D := fun _ _ h _ ha j hj ↦ ha j (h.trans hj)
    have hincl : {a | K a = ∞} ⊆ ⋃ N, D N := by
      intro a ha
      have hev := ((hescape a ha).comp hφ.tendsto_atTop).eventually
        (eventually_gt_nhds (ENNReal.natCast_lt_top M))
      exact mem_iUnion.mpr (eventually_atTop.1 hev)
    have hbound (N : ℕ) : μ.real (D N) ≤ δ := by
      obtain ⟨j, hj, hsmall⟩ := ((eventually_ge_atTop N).and hM).exists
      have hsub : D N ⊆ {a | (M : ℝ≥0∞) < B (φ j) a} := fun a ha ↦ ha j hj
      exact (measureReal_mono hsub).trans hsmall
    have hlim := le_of_tendsto (tendsto_mass_of_increasing μ hD) (Eventually.of_forall hbound)
    exact hgap.not_ge ((measureReal_mono (μ := μ) hincl).trans hlim)

/-- SM-T08's vanishing supremum tail is equivalent to one asymptotically tight
subsequence, given measurability and pathwise escape for the actual cutoff actions. -/
theorem budget_coverage_iff_exists_tight_subsequence
    (μ : Measure α) [IsProbabilityMeasure μ] (B : ℕ → α → ℝ≥0∞)
    (hB : ∀ n, Measurable (B n))
    (hescape : ∀ a, (⨆ n, B n a) = ∞ → Tendsto (fun n ↦ B n a) atTop (𝓝 ∞)) :
    Tendsto (fun M : ℕ ↦ μ.real {a | (M : ℝ≥0∞) < ⨆ n, B n a}) atTop (𝓝 0) ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ tightAlong μ B φ := by
  rw [← infiniteBudget_null_iff_exists_tight_subsequence μ B hB hescape,
    ← measureReal_eq_zero_iff]
  have hlim := tendsto_budget_tail μ (fun a ↦ ⨆ n, B n a) (Measurable.iSup hB)
  exact ⟨fun hz ↦ tendsto_nhds_unique hlim hz, fun hz ↦ hz ▸ hlim⟩

end StrongMeasureman
