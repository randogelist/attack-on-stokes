import NOWHERE_DENSE_SPECTRAL_SET.NativePreassembly

/-! R7 constructive fusion receiver. The supplied stage data are real
measurable sets and finite frequency sets, not assumed spectral sets.
A schedule yields countably infinite orthogonality; completion is reduced
to approximation of a countable dense test family by finite sums. -/

set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology BigOperators

structure FusionSchedule (d : ℕ) where
  container : Set (Fin d → ℝ)
  bounded : Bornology.IsBounded container
  nowhereDense : IsNowhereDense container
  A : ℕ → Set (Fin d → ℝ)
  freq : ℕ → Finset (Fin d → ℝ)
  initialSub : A 0 ⊆ container
  decreasing : Antitone A
  measurable : ∀ n, MeasurableSet (A n)
  finiteMass : volume (A 0) ≠ ⊤
  lowerMass : ℝ≥0∞
  lowerPositive : 0 < lowerMass
  massBound : ∀ n, lowerMass ≤ volume (A n)
  growing : ∀ i j, i ≤ j → freq i ⊆ freq j
  cardinal : ∀ n, n ≤ (freq n).card
  gram : ∀ n, ∀ ξ ∈ freq n, ∀ η ∈ freq n, ξ ≠ η →
    gramMoment (A n) ξ η = 0

def FusionSchedule.limitSet {d : ℕ} (S : FusionSchedule d) : Set (Fin d → ℝ) :=
  ⋂ n, S.A n

def FusionSchedule.limitFreq {d : ℕ} (S : FusionSchedule d) : Set (Fin d → ℝ) :=
  ⋃ n, (S.freq n : Set (Fin d → ℝ))

theorem NDS_schedule_admissible {d : ℕ} (S : FusionSchedule d) :
    Bornology.IsBounded S.limitSet ∧ MeasurableSet S.limitSet ∧
      IsNowhereDense S.limitSet ∧ 0 < volume S.limitSet :=
  NDS_fusion_admissible S.container S.bounded S.nowhereDense
    S.A S.initialSub S.decreasing S.measurable S.finiteMass
    S.lowerMass S.lowerPositive S.massBound

theorem NDS_schedule_limitFinite {d : ℕ} (S : FusionSchedule d) :
    volume S.limitSet ≠ ⊤ :=
  ne_top_of_le_ne_top S.finiteMass (measure_mono (iInter_subset S.A 0))

theorem NDS_schedule_infinite {d : ℕ} (S : FusionSchedule d) :
    S.limitFreq.Infinite := by
  classical
  intro h
  let n := h.toFinset.card + 1
  have hs : S.freq n ⊆ h.toFinset := by
    intro ξ hξ
    apply h.mem_toFinset.mpr
    exact mem_iUnion.mpr ⟨n, hξ⟩
  have hh := (S.cardinal n).trans (Finset.card_le_card hs)
  exact (Nat.not_succ_le_self _) hh

theorem NDS_schedule_orthogonal {d : ℕ} (S : FusionSchedule d) :
    orthogonalPair S.limitSet S.limitFreq := by
  apply NDS_orthogonalPair_limit S.A S.limitFreq S.decreasing S.measurable
    S.finiteMass (NDS_schedule_admissible S).2.2.2
  intro ξ hξ η hη hne
  obtain ⟨i,hi⟩ := mem_iUnion.mp hξ
  obtain ⟨j,hj⟩ := mem_iUnion.mp hη
  refine eventually_atTop.2 ⟨max i j, ?_⟩
  intro n hn
  exact S.gram n ξ (S.growing i n ((le_max_left i j).trans hn) hi)
    η (S.growing j n ((le_max_right i j).trans hn) hj) hne

theorem NDS_infiniteOrthogonality_of_schedule {d : ℕ} (hd : 2 ≤ d)
    (S : FusionSchedule d) : InfiniteOrthogonalityEndpoint := by
  obtain ⟨hb,hm,hn,hp⟩ := NDS_schedule_admissible S
  exact ⟨d,hd,S.limitSet,S.limitFreq,hb,hm,hn,hp,
    NDS_schedule_infinite S,NDS_schedule_orthogonal S⟩

/-- Countable dense test approximation is sufficient for the actual
topological linear span, with explicit finite coefficient vectors. -/
theorem NDS_dense_span_of_test_approx
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {ι : Type*} (e : ι → X) (L : Set ι) (test : ℕ → X)
    (hd : DenseRange test)
    (ha : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ s : Finset ι, (∀ a ∈ s, a ∈ L) ∧
        ∃ c : ι → ℂ, ‖test n - ∑ a ∈ s, c a • e a‖ < ε) :
    (Submodule.span ℂ (Set.range fun a : L => e a.1)).topologicalClosure = ⊤ := by
  classical
  let P := Submodule.span ℂ (Set.range fun a : L => e a.1)
  have ht : Set.range test ⊆ closure (P : Set X) := by
    rintro u ⟨n,rfl⟩
    refine Metric.mem_closure_iff.mpr ?_
    intro ε hε
    obtain ⟨s,hs,c,hc⟩ := ha n ε hε
    refine ⟨∑ a ∈ s, c a • e a, ?_, ?_⟩
    · apply Submodule.sum_mem
      intro a hmem
      exact Submodule.smul_mem P _ (Submodule.subset_span ⟨⟨a,hs a hmem⟩,rfl⟩)
    · simpa only [dist_eq_norm] using hc
  have hh := closure_minimal ht isClosed_closure
  rw [hd.closure_eq] at hh
  change P.topologicalClosure = ⊤
  apply top_unique
  intro u _
  change u ∈ closure (P : Set X)
  exact hh (mem_univ u)

/-- Exact spectral completeness receiver on the same limit set and same
frequencies as the orthogonal fusion; no external model identification. -/
theorem NDS_remote_of_denseTest_schedule {d : ℕ} (hd : 2 ≤ d)
    (S : FusionSchedule d)
    (test : ℕ → Lp ℂ 2 (volume.restrict S.limitSet))
    (hDense : DenseRange test)
    (hApprox : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ s : Finset (Fin d → ℝ), (∀ a ∈ s, a ∈ S.limitFreq) ∧
      ∃ c : (Fin d → ℝ) → ℂ,
        ‖test n - ∑ a ∈ s, c a •
          (exponentialCharacter_memLp (NDS_schedule_limitFinite S) a).toLp
            (exponentialCharacter a)‖ < ε) : RemoteEndpoint := by
  let e : (Fin d → ℝ) → Lp ℂ 2 (volume.restrict S.limitSet) := fun a =>
    (exponentialCharacter_memLp (NDS_schedule_limitFinite S) a).toLp
      (exponentialCharacter a)
  have hm := NDS_schedule_admissible S
  obtain ⟨hm',hp,hf,ho⟩ := NDS_schedule_orthogonal S
  have hc := NDS_dense_span_of_test_approx e S.limitFreq test hDense hApprox
  exact ⟨d,hd,S.limitSet,hm.1,hm.2.1,hm.2.2.1,hp,S.limitFreq,
    hm',hp,NDS_schedule_limitFinite S,ho,hc⟩

#print axioms NDS_schedule_admissible
#print axioms NDS_schedule_limitFinite
#print axioms NDS_schedule_infinite
#print axioms NDS_schedule_orthogonal
#print axioms NDS_infiniteOrthogonality_of_schedule
#print axioms NDS_dense_span_of_test_approx
#print axioms NDS_remote_of_denseTest_schedule

end NowhereDenseSpectralNative
