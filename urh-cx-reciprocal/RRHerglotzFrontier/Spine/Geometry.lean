import RRHerglotzFrontier.Spine.Selection

set_option autoImplicit false
noncomputable section
namespace URHConditional.RRHerglotzFrontier

/-- All indices with 3+j in the same dyadic interval have the same block,
including the interval clipped at the left endpoint. -/
theorem block_eq_of_bounds {i j : ℕ} (h₁ : block i ≤ 3 + j)
    (h₂ : 3 + j < 2 * block i) : block j = block i := by
  have hpow : 3 + j < 2 ^ (Nat.log 2 (3 + i) + 1) := by
    rw [pow_succ, Nat.mul_comm]
    exact h₂
  have hlog : Nat.log 2 (3 + j) = Nat.log 2 (3 + i) :=
    Nat.log_eq_of_pow_le_of_lt_pow h₁ hpow
  unfold block
  rw [hlog]

private theorem same_block_windows {i j : ℕ} (m l : ℕ) (h : block j = block i) :
    spanLen m j = spanLen m i ∧ middle m l j = middle m l i := by
  unfold middle spanLen «first»
  rw [h]
  exact ⟨rfl, rfl⟩

/-- The selected nodes of a compressed block are exactly its central interval.
The largest extrapolation distance is at most three quarters of its scale. -/
theorem central_geometry (L : Input) (m : ℕ) (i : Fin m)
    (h : ¬ spanLen m i.val < 2 * degreeCount L m) :
    let l := degreeCount L m
    let a := middle m l i.val
    let A := block i.val
    (0 < A) ∧ A ≤ 3+a ∧ A ≤ 3+i.val ∧ a+l ≤ m ∧
    (∃ r : ℕ, 4*r ≤ 3*A ∧ a+l ≤ i.val+1+r ∧ i.val ≤ a+r) ∧
    (∀ j : Fin m, a ≤ j.val → j.val < a+l → block j.val = A ∧ j ∈ chosen L m) ∧
    (∀ j : Node L m, block j.val.val = A → a ≤ j.val.val ∧ j.val.val < a+l) := by
  let l := degreeCount L m
  let a := middle m l i.val
  let A := block i.val
  let n := spanLen m i.val
  have hl : 1 ≤ l := (degreeCount_bound L m).1
  have hc : 2*l ≤ n := Nat.le_of_not_gt h
  have hn : n = min m (2*A - 3) - (A - 3) := rfl
  have ha : a = (A - 3) + (n - l)/2 := rfl
  have hi : A - 3 ≤ i.val ∧ i.val < A - 3 + n := block_bounds i
  have hsize : n ≤ A := by omega
  have hpos : 0 < A := by omega
  have hidx : A ≤ 3+i.val := by omega
  have hleft : A ≤ 3+a := by omega
  have hright : 3 + (a+l) ≤ 2*A := by omega
  have htop : a+l ≤ m := by omega
  have hr : 4*(3*A/4) ≤ 3*A ∧ a+l ≤ i.val+1+3*A/4 ∧ i.val ≤ a+3*A/4 := by
    omega
  refine ⟨hpos, hleft, hidx, htop, ⟨3*A/4, hr⟩, ?_, ?_⟩
  · intro j hj hj'
    change a ≤ j.val at hj
    change j.val < a+l at hj'
    have hb : block j.val = block i.val :=
      block_eq_of_bounds (i := i.val) (j := j.val) (by change A ≤ 3 + j.val; omega)
        (by change 3 + j.val < 2 * A; omega)
    refine ⟨hb, ?_⟩
    have hm : middle m l j.val = a := (same_block_windows m l hb).2
    unfold chosen
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Or.inr ?_⟩
    change middle m l j.val ≤ j.val ∧ j.val < middle m l j.val + l
    rw [hm]
    exact ⟨hj, hj'⟩
  · intro j hj
    have hb : block j.val.val = block i.val := hj
    have hs := same_block_windows m (degreeCount L m) hb
    have hmem := chosen_cases L j.val j.property
    rw [hs.1, hs.2] at hmem
    exact hmem.resolve_left h

end URHConditional.RRHerglotzFrontier
end
