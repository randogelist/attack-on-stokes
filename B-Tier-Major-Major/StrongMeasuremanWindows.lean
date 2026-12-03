import StrongMeasuremanWindowCore
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Original-trace admission from compatible windows (SM03)

Window index n stands for the positive integer horizon n + 1. Shortening a raw
witness requires only existence of a shorter witness with the same trace. The
equal-trace quotient makes the restriction canonical. To identify the resulting
families with a separately selected global space, its actual realization and
trace-preserving restriction are explicit inputs.
-/

open Set MeasureTheory AttackOnStokes
open scoped ENNReal

namespace StrongMeasureman

universe u v w

namespace Windows

variable {D : Type u} (W : Windows.{u,v} D)

/-- The admitted event on one window is the actual image of the readout. -/
def admitted (n : ℕ) : Set D := range (W.trace n)

theorem range_read (n : ℕ) : range (W.read n) = W.admitted n :=
  Set.ext (W.exists_class_iff n)

theorem admitted_antitone : Antitone W.admitted := fun _ _ h => W.shorten h

theorem exists_family_of_mem_iInter (a : D) (ha : a ∈ ⋂ n, W.admitted n) :
    ∃ c : W.Family, ∀ n, W.read n (c.atWindow n) = a :=
  W.exists_family_of_all_windows a (mem_iInter.mp ha)

variable {G : Type w} {globalTrace : G → D}

theorem range_global_eq_iInter (R : W.Realization globalTrace) :
    range globalTrace = ⋂ n, W.admitted n :=
  Set.ext fun a => by
    rw [mem_iInter]
    exact W.global_iff_all_windows R a

/-- Measurable finite windows also give a measurable selected global trace image. -/
theorem measurableSet_range_global [MeasurableSpace D] (R : W.Realization globalTrace)
    (hm : ∀ n, MeasurableSet (W.admitted n)) : MeasurableSet (range globalTrace) := by
  rw [W.range_global_eq_iInter R]
  exact MeasurableSet.iInter hm

/-- Every regular datum absent from the global image is absent on some window. -/
theorem regular_gap_eq_iUnion (R : W.Realization globalTrace) (regular : Set D) :
    regular \ range globalTrace = ⋃ n, regular \ W.admitted n := by
  ext a
  constructor
  · intro ⟨hr, hg⟩
    obtain ⟨n, hn⟩ := (W.missing_global_iff_missing_window R a).mp hg
    exact mem_iUnion.mpr ⟨n, hr, hn⟩
  · intro ha
    obtain ⟨n, hr, hn⟩ := mem_iUnion.mp ha
    exact ⟨hr, (W.missing_global_iff_missing_window R a).mpr ⟨n, hn⟩⟩

/-- Countable continuity from below identifies the global lift gap with the
supremum of the finite-window lift gaps. -/
theorem measure_regular_gap_eq_iSup [MeasurableSpace D] (μ : Measure D)
    (R : W.Realization globalTrace) (regular : Set D) :
    μ (regular \ range globalTrace) = ⨆ n, μ (regular \ W.admitted n) := by
  rw [W.regular_gap_eq_iUnion R regular]
  apply Monotone.measure_iUnion
  exact fun _ _ h _ hx ↦ ⟨hx.1, fun hmem ↦ hx.2 (W.admitted_antitone h hmem)⟩

theorem full_measure_iff_all_windows [MeasurableSpace D] (μ : Measure D)
    [IsProbabilityMeasure μ] (R : W.Realization globalTrace)
    (hm : ∀ n, MeasurableSet (W.admitted n)) :
    μ (range globalTrace) = 1 ↔ ∀ n, μ (W.admitted n) = 1 := by
  rw [W.range_global_eq_iInter R]
  constructor
  · intro h n
    exact le_antisymm prob_le_one (h ▸ measure_mono (iInter_subset W.admitted n))
  · intro h
    rw [W.admitted_antitone.measure_iInter (fun n ↦ (hm n).nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩]
    simp [h]

end Windows
end StrongMeasureman
