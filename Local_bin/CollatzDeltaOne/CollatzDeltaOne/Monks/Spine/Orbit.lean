import CollatzDeltaOne.Monks.Spine.Statement

namespace CollatzDeltaOne.Monks

open CollatzAP
open CollatzDensity (ordinaryOrbit OrdinaryTerminates OrdinaryCollatz)

set_option autoImplicit false

theorem hitBy_iff (T n : ℕ) :
    hitBy T n ↔ ∃ t : ℕ, t ≤ T ∧ ordinaryOrbit t n = 1 := by
  unfold hitBy
  rw [Finset.card_pos]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
    exact ⟨t, Nat.lt_succ_iff.mp (Finset.mem_range.mp ht), he⟩
  · rintro ⟨t, ht, he⟩
    exact ⟨t, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ht), he⟩⟩

theorem hitBy_terminates {T n : ℕ} (h : hitBy T n) : OrdinaryTerminates n := by
  obtain ⟨t, _, he⟩ := (hitBy_iff T n).mp h
  exact ⟨t, he⟩

/-- Finite exhaustion uses no rate for the hitting time. -/
theorem finite_deadline (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ i ∈ s, OrdinaryTerminates (f i)) :
    ∃ T : ℕ, ∀ i ∈ s, hitBy T (f i) := by
  classical
  have hex : ∀ i : ℕ, ∃ t : ℕ, i ∈ s → ordinaryOrbit t (f i) = 1 := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨t, ht⟩ := hs i hi
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose t ht using hex
  refine ⟨s.sup t, ?_⟩
  intro i hi
  exact (hitBy_iff _ _).mpr ⟨t i, Finset.le_sup (f := t) hi, ht i hi⟩

/-- The project already simulates both the shortcut and ordinary maps. -/
theorem same_outcome {x y : ℕ} (hm : Meets x y) :
    OrdinaryTerminates x ↔ OrdinaryTerminates y := by
  rw [← CollatzDensity.terminates_iff_ordinary x,
    ← CollatzDensity.terminates_iff_ordinary y]
  exact ⟨terminates_of_meets (meets_symm hm), terminates_of_meets hm⟩

theorem double_outcome (n : ℕ) :
    OrdinaryTerminates (2 * n) ↔ OrdinaryTerminates n :=
  same_outcome (show Meets (2 * n) n from ⟨1, 0, h_double n⟩)

theorem odd_outcome (i : ℕ) :
    OrdinaryTerminates (2 * i + 1) ↔ OrdinaryTerminates (apTerm i) :=
  same_outcome (show Meets (2 * i + 1) (apTerm i) from
    ⟨1, 0, h_double_add_one i⟩)

/-- The progression 2 mod 3 is sufficient by elementary parity descent. -/
theorem of_progression (hp : Progression) : OrdinaryCollatz := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n % 2 = 0
    · have hsmall : n / 2 < n := by omega
      have hpos : 0 < n / 2 := by omega
      have h := (double_outcome (n / 2)).mpr (ih (n / 2) hsmall hpos)
      rwa [show 2 * (n / 2) = n by omega] at h
    · have h := (odd_outcome (n / 2)).mpr (hp (n / 2))
      rwa [show 2 * (n / 2) + 1 = n by omega] at h

theorem progression_iff : Progression ↔ OrdinaryCollatz := by
  refine ⟨of_progression, ?_⟩
  intro h i
  exact h (apTerm i) (by unfold apTerm; omega)

end CollatzDeltaOne.Monks
