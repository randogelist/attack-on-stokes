import FRONTIER10C.BorelCH.SMZ.AdditiveBasis.Spine.Reflection
import FRONTIER10C.BorelCH.SMZ.AdditiveBasis.Spine.Fibers

namespace FRONTIER10C.BorelCH.SMZ.AdditiveBasis

open scoped Pointwise

set_option autoImplicit false

/-- Fix the head r and put a proposed enumeration of its fiber in the tail.
The first summand chosen for that sequence escapes the whole enumeration. -/
theorem diagonal_fiber (x : (ℕ → ℝ) → ℝ)
    (hout : ∀ t : ℕ → ℝ, x t ∉ Set.range t)
    {S : Set ℝ} (hx : ∀ t : ℕ → ℝ, x t ∈ S) (hy : ∀ t : ℕ → ℝ, t 0 - x t ∈ S)
    (r : ℝ) : ¬ (sumFiber S r).Countable := by
  intro hc
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.mp hc
  let t : ℕ → ℝ := fun n => Nat.casesOn (motive := fun _ => ℝ) n r f
  have hmem : x t ∈ sumFiber S r := ⟨hx t, hy t⟩
  obtain ⟨n, hn⟩ := hf hmem
  exact hout t ⟨Nat.succ n, hn⟩

/-- A single schedule handles all sums and all dense open tests. -/
theorem selection_with_fibers (h : CH) (U : (ℕ → ℝ) → Set ℝ)
    (ho : ∀ s, IsOpen (U s)) (hd : ∀ s, Dense (U s)) :
    ∃ S : Set ℝ, (∀ r : ℝ, ¬ (sumFiber S r).Countable) ∧
      ∀ s, (S \ U s).Countable := by
  classical
  obtain ⟨R, htotal, hsmall⟩ := schedule_of_ch h
  have meet (t : ℕ → ℝ) :
      ∃ z : ℝ, z ∉ Set.range t ∧ ∀ s, R s t → z ∈ U s ∧ t 0 - z ∈ U s :=
    meet_pair_avoiding U ho hd (hsmall t) t (t 0)
  choose x hout hin using meet
  let y : (ℕ → ℝ) → ℝ := fun t => t 0 - x t
  refine ⟨Set.range x ∪ Set.range y, ?_, ?_⟩
  · exact diagonal_fiber x hout (S := Set.range x ∪ Set.range y)
      (fun t => Or.inl ⟨t, rfl⟩) (fun t => Or.inr ⟨t, rfl⟩)
  · intro s
    refine (((hsmall s).image x).union ((hsmall s).image y)).mono ?_
    rintro z ⟨hz, hmiss⟩
    rcases hz with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hts : R t s :=
        (htotal t s).resolve_right (fun hst => hmiss (hin t s hst).1)
      exact Or.inl ⟨t, hts, rfl⟩
    · have hts : R t s :=
        (htotal t s).resolve_right (fun hst => hmiss (hin t s hst).2)
      exact Or.inr ⟨t, hts, rfl⟩

/-- Preserve the original selection interface. -/
theorem additive_selection (h : CH) (U : (ℕ → ℝ) → Set ℝ)
    (ho : ∀ s, IsOpen (U s)) (hd : ∀ s, Dense (U s)) :
    ∃ S : Set ℝ, ¬ S.Countable ∧ S + S = Set.univ ∧
      ∀ s, (S \ U s).Countable := by
  obtain ⟨S, hf, he⟩ := selection_with_fibers h U ho hd
  exact ⟨S, uncountable_of_fibers hf, sum_of_fibers hf, he⟩

end FRONTIER10C.BorelCH.SMZ.AdditiveBasis
