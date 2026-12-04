import StrongMeasuremanNullSets
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Interpretation of the native countable-exception argument for a measure. -/

namespace StrongMeasureman

open Set MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Monotonicity and countable subadditivity give the null ideal of a measure. -/
def measureNullIdeal (μ : Measure Ω) : NullIdeal Ω :=
  NullIdeal.ofDisjointUnions (fun A => μ A = 0) measure_empty
    (fun hsub hn => measure_mono_null (fun x hx => hsub x hx) hn) fun A hdisjoint hn => by
      have pairwise : Pairwise (fun i j => Disjoint (A i : Set Ω) (A j)) :=
        fun i j hij => Set.disjoint_left.mpr (fun x hx hy => hdisjoint i j hij x hx hy)
      have hu : (fun x => ∃ n, A n x) = ⋃ n, (A n : Set Ω) := by
        ext x
        exact mem_iUnion.symm
      rw [hu]
      apply le_antisymm _ bot_le
      exact (OuterMeasureClass.measure_iUnion_nat_le μ A pairwise).trans (by simp [hn])

/-- Countable conjunction for measurable events in the original probability law. -/
theorem measure_iInter_eq_one_iff (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Nat → Set Ω) (hA : ∀ n, MeasurableSet (A n)) :
    μ (⋂ n, A n) = 1 ↔ ∀ n, μ (A n) = 1 := by
  let I := measureNullIdeal μ
  have full {s : Set Ω} (hs : MeasurableSet s) : μ s = 1 ↔ I.Conull s :=
    (prob_compl_eq_zero_iff hs).symm
  have hi : (⋂ n, A n) = (fun x => ∀ n, A n x) := by
    ext x
    exact mem_iInter
  rw [full (MeasurableSet.iInter hA), hi]
  exact (I.conull_forall_iff A).trans (forall_congr' (fun n => (full (hA n)).symm))

end StrongMeasureman
