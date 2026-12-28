import RoyalCourtWOB.Spine.GroundLift

/-!
For the chosen tower the precise obstruction to survival is one real
which meets and misses each level arbitrarily far out. This test needs
neither countable bounds nor a preservation theorem for all P-points.
-/
namespace RoyalCourtWOB

set_option autoImplicit false

universe u

def SplitsTower {κ : Type u} (T : κ → Set ℕ) (t : Set ℕ) : Prop :=
  ∀ (i : κ) (k : ℕ), (∃ n ≥ k, n ∈ T i ∧ n ∈ t) ∧ (∃ n ≥ k, n ∈ T i ∧ n ∉ t)

variable {κ : Type u} [LinearOrder κ] {old : Family} {T : κ → Set ℕ}

theorem tower_member_iff (H : TraceTower old T) (tails : ∀ k : ℕ, old (Set.Ici k))
    (t : Set ℕ) :
    generated (towerFamily old T) t ↔ ∃ i, AlmostSubset (T i) t := by
  constructor
  · rintro ⟨s, ⟨_, i, hi⟩, hst⟩
    exact ⟨i, hi.trans (AlmostSubset.of_subset hst)⟩
  · rintro ⟨i, hi⟩
    exact (freeTraceUltra_of_tower H).shrink tails (s := T i)
      ⟨H.stage i, i, AlmostSubset.refl (T i)⟩ hi

/-- Pointwise criterion. Both sides of the split must be unbounded. -/
theorem splits_iff_undecided (H : TraceTower old T) (tails : ∀ k : ℕ, old (Set.Ici k))
    (t : Set ℕ) : SplitsTower T t ↔
      ¬ (generated (towerFamily old T) t ∨ generated (towerFamily old T) tᶜ) := by
  rw [tower_member_iff H tails t, tower_member_iff H tails tᶜ]
  constructor
  · intro hs
    rintro (⟨i, k, hk⟩ | ⟨i, k, hk⟩)
    · obtain ⟨n, hn, hi, ht⟩ := (hs i k).2
      exact ht (hk n hn hi)
    · obtain ⟨n, hn, hi, ht⟩ := (hs i k).1
      exact hk n hn hi ht
  · intro h i k
    constructor
    · by_contra hn
      apply h
      right
      exact ⟨i, k, fun n hkn hi ht => hn ⟨n, hkn, hi, ht⟩⟩
    · by_contra hn
      apply h
      left
      refine ⟨i, k, ?_⟩
      intro n hkn hi
      by_contra ht
      exact hn ⟨n, hkn, hi, ht⟩

theorem decisions_of_no_split (H : TraceTower old T) (tails : ∀ k : ℕ, old (Set.Ici k))
    (h : ¬ ∃ t, SplitsTower T t) : DecidesSubsets (towerFamily old T) := by
  intro t
  have hd : generated (towerFamily old T) t ∨ generated (towerFamily old T) tᶜ := by
    by_contra hn
    exact h ⟨t, (splits_iff_undecided H tails t).mpr hn⟩
  rcases hd with ⟨s, hs, hst⟩ | ⟨s, hs, hst⟩
  · exact ⟨s, hs, Or.inl hst⟩
  · exact ⟨s, hs, Or.inr hst⟩

theorem tower_ultra_iff_no_split (H : TraceTower old T)
    (tails : ∀ k : ℕ, old (Set.Ici k)) :
    Ultra (generated (towerFamily old T)) ↔ ¬ ∃ t, SplitsTower T t := by
  constructor
  · rintro hu ⟨t, ht⟩
    exact (splits_iff_undecided H tails t).mp ht (hu.dichotomy t)
  · intro h
    have hf := freeTraceUltra_of_tower H
    exact ultra_generated
      ⟨⟨Set.univ, hf.top⟩, hf.free,
        fun s t hs ht => ⟨s ∩ t, hf.both s t hs ht, by intro x hx; exact hx⟩⟩
      (decisions_of_no_split H tails h)

end RoyalCourtWOB
