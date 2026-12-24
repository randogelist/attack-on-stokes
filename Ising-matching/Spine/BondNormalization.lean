import Spine.BondFiniteRoots

namespace IsingMatching

theorem BOND_CENTER_NOT_BOUNDARY (R : ℕ) (hR : 0 < R) :
    ¬ IsingCriticality.OnBoxBoundary 3 R (IsingCriticality.boxCenter 3 R) := by
  rintro ⟨i, hi⟩
  change R = 0 ∨ R = 2 * R at hi
  omega

theorem BOND_EMPTY_REACHABLE_EQ (R : ℕ) (x y : BondVertex R)
    (h : (openGraph R ∅).Reachable x y) : x = y := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => rfl
  | cons h _ => simp [openGraph] at h

theorem BOND_EMPTY_DISCONNECTED (R : ℕ) (hR : 0 < R) :
    ¬ boundaryConnected R ∅ := by
  rintro ⟨x, hx, hr⟩
  have he := BOND_EMPTY_REACHABLE_EQ R _ _ hr
  exact BOND_CENTER_NOT_BOUNDARY R hR (he.symm ▸ hx)

theorem BOND_ZERO (R : ℕ) (hR : 0 < R) : bondW R 0 = 0 := by
  classical
  unfold bondW
  apply Finset.sum_eq_zero
  intro A hA
  by_cases ha : A = ∅
  · subst A
    simp [BOND_EMPTY_DISCONNECTED R hR]
  · have hc : A.card ≠ 0 := by simpa using ha
    split_ifs
    · simp [zero_pow hc]
    · rfl

theorem BOND_ONE_OF_CONNECTED (R : ℕ) (h : boundaryConnected R (bondEdges R)) :
    bondW R 1 = 1 := by
  classical
  unfold bondW
  rw [Finset.sum_eq_single (bondEdges R)]
  · simp [h]
  · intro A hA hne
    have hs := Finset.mem_powerset.mp hA
    have hc : A.card < (bondEdges R).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hne⟩)
    have hd : (bondEdges R).card - A.card ≠ 0 := by omega
    split_ifs
    · simp [zero_pow hd]
    · rfl
  · intro hn
    exact (hn (Finset.mem_powerset.mpr (Finset.Subset.refl _))).elim

end IsingMatching
