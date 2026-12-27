import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
Inner probabilities of sample tests. A measured subset of an alarm
event can be used without assuming that evaluating a maximal solution
at a fixed time is Borel in the initial datum.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace MMSMPhysical.RestartGrid

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

def core (S : Set X) : Set X := (toMeasurable μ Sᶜ)ᶜ

def inside (S : Set X) : ℝ≥0∞ := μ (core μ S)

theorem measurable_core (S : Set X) : MeasurableSet (core μ S) :=
  (measurableSet_toMeasurable μ Sᶜ).compl

theorem core_subset (S : Set X) : core μ S ⊆ S := by
  intro x hx
  by_contra hn
  exact hx (subset_toMeasurable μ Sᶜ hn)

theorem inside_le (S : Set X) : inside μ S ≤ μ S :=
  measure_mono (core_subset μ S)

variable [IsFiniteMeasure μ]

/-- The measured core realizes the largest mass of any measurable subset. -/
theorem le_inside {B S : Set X} (hB : MeasurableSet B) (h : B ⊆ S) :
    μ B ≤ inside μ S := by
  have hc : Sᶜ ⊆ Bᶜ := fun _ hx hb => hx (h hb)
  calc
    μ B = μ (Bᶜ)ᶜ := by rw [compl_compl]
    _ = μ univ - μ Bᶜ := measure_compl hB.compl (measure_ne_top μ _)
    _ ≤ μ univ - μ Sᶜ := tsub_le_tsub_left (measure_mono hc) _
    _ = inside μ S := by
      unfold inside core
      rw [measure_compl (measurableSet_toMeasurable μ Sᶜ) (measure_ne_top μ _),
        measure_toMeasurable]

theorem inside_of_measurable {S : Set X} (hS : MeasurableSet S) : inside μ S = μ S :=
  le_antisymm (inside_le μ S) (le_inside μ hS Subset.rfl)

/-- Every mesh covers D. False alarms disappear pointwise, without any
monotonicity requirement on the meshes or measurability of their union. -/
theorem inside_limit {D : Set X} (hD : MeasurableSet D) (S : ℕ → Set X)
    (cover : ∀ k, D ⊆ S k)
    (clear : ∀ x, x ∉ D → ∀ᶠ k in atTop, x ∉ S k) :
    Tendsto (fun k => inside μ (S k)) atTop (𝓝 (μ D)) := by
  let T (m : ℕ) := D ∪ ⋃ k, ⋃ (_ : m ≤ k), core μ (S k)
  have ht (m : ℕ) : MeasurableSet (T m) :=
    hD.union (MeasurableSet.iUnion fun k =>
      MeasurableSet.iUnion fun _ => measurable_core μ (S k))
  have ha : Antitone T := by
    intro m n hmn x hx
    change x ∈ D ∪ ⋃ k, ⋃ (_ : n ≤ k), core μ (S k) at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    obtain ⟨hnk, h⟩ := mem_iUnion.mp hk
    exact Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hmn.trans hnk, h⟩⟩)
  have he : (⋂ m, T m) = D := by
    ext x
    constructor
    · intro hx
      by_contra hn
      obtain ⟨m, hm⟩ := eventually_atTop.1 (clear x hn)
      have hx' : x ∈ D ∪ ⋃ k, ⋃ (_ : m ≤ k), core μ (S k) := mem_iInter.mp hx m
      obtain ⟨k, hk⟩ := mem_iUnion.mp (Or.resolve_left hx' hn)
      obtain ⟨hmk, h⟩ := mem_iUnion.mp hk
      exact hm k hmk (core_subset μ (S k) h)
    · exact fun hx => mem_iInter.mpr fun _ => Or.inl hx
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := T)
    (fun m => (ht m).nullMeasurableSet) ha ⟨0, measure_ne_top μ _⟩
  rw [he] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k => le_inside μ hD (cover k)) ?_
  intro k
  change μ (core μ (S k)) ≤ μ (T k)
  refine measure_mono ?_
  intro x hx
  exact Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨le_rfl, hx⟩⟩)

end MMSMPhysical.RestartGrid
end
