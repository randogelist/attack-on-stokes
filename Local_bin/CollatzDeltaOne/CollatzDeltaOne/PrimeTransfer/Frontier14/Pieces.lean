import CollatzDeltaOne.Spine.Statement

noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Frontier14
open Filter Topology Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

open CollatzAP

/-- Both harmonic weights and deadline counts use this same disjoint union. -/
theorem disjoint_pieces {R : Finset ℕ}
    (hsep : ∀ t ∈ R, ∀ u ∈ R, ∀ k, orbit k t = u → t = u)
    (U : ℕ → Finset ℕ)
    (paths : ∀ t ∈ R, ∀ x ∈ U t, ∃ k, orbit k x = t) :
    Set.PairwiseDisjoint (↑R : Set ℕ) U := by
  intro t ht u hu hne
  apply Finset.disjoint_left.mpr
  intro x hxt hxu
  obtain ⟨i,hi⟩ := paths t ht x hxt
  obtain ⟨j,hj⟩ := paths u hu x hxu
  apply hne
  rcases le_total i j with hij | hji
  · apply hsep t ht u hu (j-i)
    rw [← hi, ← orbit_add, Nat.sub_add_cancel hij, hj]
  · symm
    apply hsep u hu t ht (i-j)
    rw [← hj, ← orbit_add, Nat.sub_add_cancel hji, hi]

end CollatzDeltaOne.PrimeTransfer.Frontier14
end
