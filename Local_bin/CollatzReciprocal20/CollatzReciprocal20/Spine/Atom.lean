import CollatzReciprocal20.Spine.WordSplit

/-! Anti-concentration in a fresh block of L pairs. The count outside
that block may be fixed. The admissible counts inside are bounded by
the number of possible carry records. -/

namespace CollatzRS20
open Finset
set_option maxHeartbeats 8000000

private theorem level_as_sum (m i : ℕ) :
    (prefixLevel m i).card = ∑ w : BWord m, if wordOnes w = i then 1 else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] <;> rfl

theorem prefixLevel_card (m i : ℕ) : (prefixLevel m i).card = m.choose i := by
  induction m generalizing i with
  | zero =>
    cases i <;> simp [level_as_sum, wordOnes, prefixCard]
  | succ m ih =>
    rw [level_as_sum, ← (prefixEquiv m).sum_comp (fun w : BWord (m+1) =>
      if wordOnes w = i then (1:ℕ) else 0), Fintype.sum_prod_type, Fin.sum_univ_two]
    have hb (b : Fin 2) (u : BWord m) :
        wordOnes (prefixEquiv m (b,u)) = wordOnes u + b.val := prefixCons_ones b u
    simp only [hb, show (0 : Fin 2).val = 0 by rfl, show (1 : Fin 2).val = 1 by rfl, add_zero]
    cases i with
    | zero =>
      simp only [Nat.succ_ne_zero, if_false, sum_const_zero, add_zero, ← level_as_sum,
        ih, Nat.choose_zero_right]
    | succ i =>
      simp only [Nat.succ.injEq, ← level_as_sum, ih, Nat.choose_succ_succ'] <;> omega

theorem central_square (L : ℕ) :
    (L+1) * (Nat.centralBinom L)^2 ≤ (4^L)^2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hmul : (L+2) * (2*(2*L+1))^2 ≤ (L+1)^2 * 4^2 * (L+1) := by
      nlinarith
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (L+1)^2 by positivity)
    calc
      _ = (L+2) * ((L+1)*Nat.centralBinom (L+1))^2 := by ring
      _ = ((L+2)*(2*(2*L+1))^2) * (Nat.centralBinom L)^2 := by
        rw [Nat.succ_mul_centralBinom_succ]; ring
      _ ≤ ((L+1)^2*4^2*(L+1)) * (Nat.centralBinom L)^2 := Nat.mul_le_mul_right _ hmul
      _ ≤ (L+1)^2*4^2*(4^L)^2 := by
        rw [mul_assoc ((L+1)^2*4^2)]
        exact Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ 4 L]; ring

/-- At most one count per record costs at most one central atom per record. -/
theorem sparse_count_bound {α : Type*} (L : ℕ) (s : Finset ℕ) (records : Finset α)
    (encode : ℕ → α) (hm : ∀ i ∈ s, encode i ∈ records)
    (hi : Set.InjOn encode (↑s : Set ℕ)) :
    (L+1) * (∑ i ∈ s, (prefixLevel (2*L) i).card)^2 ≤ records.card^2 * (4^L)^2 := by
  have hc : s.card ≤ records.card :=
    Finset.card_le_card_of_injOn encode (fun i h => hm i h) hi
  have hs : (∑ i ∈ s, (prefixLevel (2*L) i).card) ≤ records.card * Nat.centralBinom L := by
    calc
      _ ≤ ∑ _i ∈ s, Nat.centralBinom L := by
        refine sum_le_sum ?_
        intro i _
        rw [prefixLevel_card]
        exact Nat.choose_le_centralBinom i L
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, Nat.cast_id]
        exact Nat.mul_le_mul_right _ hc
  calc
    _ ≤ (L+1) * (records.card * Nat.centralBinom L)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    _ = records.card^2 * ((L+1)*(Nat.centralBinom L)^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (central_square L)

end CollatzRS20
