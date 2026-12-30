import CollatzReciprocal20.Spine.OffsetMoment

/-!
Concatenate two reverse words, keeping the prefix first. The numerator
identity retains both powers exactly. The level sums include the empty
prefix and suffix, and levels outside the possible counts contribute zero.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CollatzRS20
open Finset

theorem prefixCons_ones {m : ℕ} (b : Fin 2) (w : BWord m) :
    wordOnes (prefixCons b w) = wordOnes w + b.val := by
  rw [wordOnes, prefixCons_tail, prefixCons_head]

private noncomputable def splitData (m n : ℕ) :
    {e : BWord m × BWord n ≃ BWord (m+n) //
      ∀ (u : BWord m) (v : BWord n),
        wordOnes (e (u,v)) = wordOnes u + wordOnes v ∧
        wordNum (e (u,v)) = 2 ^ n * wordNum u + 3 ^ wordOnes u * wordNum v} := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    let e : BWord 0 × BWord n ≃ BWord n := {
      toFun := Prod.snd
      invFun := fun v => ((fun i => Fin.elim0 i), v)
      left_inv := by
        intro p
        apply Prod.ext
        · funext i
          exact Fin.elim0 i
        · rfl
      right_inv := by intro v; rfl }
    refine ⟨e, ?_⟩
    intro u v
    change wordOnes v = wordOnes u + wordOnes v ∧
      wordNum v = 2 ^ n * wordNum u + 3 ^ wordOnes u * wordNum v
    simp [wordOnes, wordNum]
  | succ m ih =>
    rw [Nat.succ_add]
    let e : BWord (m+1) × BWord n ≃ BWord (m+n+1) :=
      (Equiv.prodCongr (prefixEquiv m).symm (Equiv.refl (BWord n))).trans
        ((Equiv.prodAssoc (Fin 2) (BWord m) (BWord n)).trans
          ((Equiv.prodCongr (Equiv.refl (Fin 2)) ih.val).trans (prefixEquiv (m+n))))
    refine ⟨e, ?_⟩
    intro u v
    obtain ⟨ho, hy⟩ := ih.property (wordTail u) v
    change wordOnes (prefixCons (u 0) (ih.val (wordTail u,v))) = wordOnes u + wordOnes v ∧
      wordNum (prefixCons (u 0) (ih.val (wordTail u,v))) =
        2 ^ n * wordNum u + 3 ^ wordOnes u * wordNum v
    have hu : wordOnes u = wordOnes (wordTail u) + (u 0).val := by rw [wordOnes]
    have hn : wordNum u = 3 ^ (u 0).val * wordNum (wordTail u) + 2 ^ m * (u 0).val :=
      by rw [wordNum]
    constructor
    · rw [prefixCons_ones, ho, hu]
      omega
    · rw [prefixCons_num, hy, hn, hu, pow_add 2 m n, pow_add 3]
      ring

noncomputable def splitEquiv (m n : ℕ) : BWord m × BWord n ≃ BWord (m+n) :=
  (splitData m n).val

theorem split_ones (m n : ℕ) (u : BWord m) (v : BWord n) :
    wordOnes (splitEquiv m n (u,v)) = wordOnes u + wordOnes v :=
  ((splitData m n).property u v).1

theorem split_num (m n : ℕ) (u : BWord m) (v : BWord n) :
    wordNum (splitEquiv m n (u,v)) = 2 ^ n * wordNum u + 3 ^ wordOnes u * wordNum v :=
  ((splitData m n).property u v).2

theorem sum_word_split (m n : ℕ) (f : BWord (m+n) → ℂ) :
    (∑ w : BWord (m+n), f w) =
      ∑ u : BWord m, ∑ v : BWord n, f (splitEquiv m n (u,v)) := by
  rw [← (splitEquiv m n).sum_comp f, Fintype.sum_prod_type]

private theorem sum_level_pairs (m n h : ℕ) (f : BWord (m+n) → ℂ) :
    (∑ w ∈ prefixLevel (m+n) h, f w) =
      ∑ u : BWord m, ∑ v : BWord n,
        if wordOnes u + wordOnes v = h then f (splitEquiv m n (u,v)) else 0 := by
  rw [prefixLevel, sum_filter, sum_word_split m n]
  simp only [split_ones]

/-- At fixed total count, each prefix level i has just one possible
suffix count h-i. This identity does not require h ≤ m+n. -/
theorem sum_level_split_sub (m n h : ℕ) (f : BWord (m+n) → ℂ) :
    (∑ w ∈ prefixLevel (m+n) h, f w) =
      ∑ i ∈ range (h+1), ∑ u ∈ prefixLevel m i, ∑ v ∈ prefixLevel n (h-i),
        f (splitEquiv m n (u,v)) := by
  rw [sum_level_pairs]
  symm
  simp only [prefixLevel, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro u _
  by_cases hu : wordOnes u ≤ h
  · have hi : wordOnes u ∈ range (h+1) := mem_range.mpr (Nat.lt_succ_of_le hu)
    simp only [sum_ite_eq, sum_ite_eq', if_pos hi]
    refine sum_congr rfl ?_
    intro v _
    by_cases hv : wordOnes v = h - wordOnes u
    · rw [if_pos hv, if_pos (by omega)]
    · rw [if_neg hv, if_neg (by omega)]
  · have hi : wordOnes u ∉ range (h+1) := by
      intro hm
      exact hu (Nat.le_of_lt_succ (mem_range.mp hm))
    simp only [sum_ite_eq, sum_ite_eq', if_neg hi]
    symm
    refine sum_eq_zero ?_
    intro v _
    exact if_neg (by omega)

private theorem sum_all_prefix_levels (m : ℕ) (f : ℕ → BWord m → ℂ) :
    (∑ i ∈ range (m+1), ∑ u ∈ prefixLevel m i, f i u) =
      ∑ u : BWord m, f (wordOnes u) u := by
  simp only [prefixLevel, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro u _
  have hi : wordOnes u ∈ range (m+1) := mem_range.mpr (Nat.lt_succ_of_le (wordOnes_le u))
  simp [hi]

/-- Alternative organization with the two level sets independent. -/
theorem sum_level_split (m n h : ℕ) (f : BWord (m+n) → ℂ) :
    (∑ w ∈ prefixLevel (m+n) h, f w) =
      ∑ i ∈ range (m+1), ∑ j ∈ range (n+1), if i+j = h then
        ∑ u ∈ prefixLevel m i, ∑ v ∈ prefixLevel n j, f (splitEquiv m n (u,v)) else 0 := by
  rw [sum_level_pairs]
  let F (i j : ℕ) (u : BWord m) (v : BWord n) : ℂ :=
    if i+j = h then f (splitEquiv m n (u,v)) else 0
  symm
  calc
    _ = ∑ i ∈ range (m+1), ∑ u ∈ prefixLevel m i, ∑ j ∈ range (n+1),
        ∑ v ∈ prefixLevel n j, F i j u v := by
      refine sum_congr rfl ?_
      intro i _
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl ?_
      intro j _
      by_cases hj : i+j = h <;> simp [F, hj]
    _ = ∑ u : BWord m, ∑ j ∈ range (n+1), ∑ v ∈ prefixLevel n j, F (wordOnes u) j u v :=
      sum_all_prefix_levels m (fun i u => ∑ j ∈ range (n+1), ∑ v ∈ prefixLevel n j, F i j u v)
    _ = _ := by
      refine sum_congr rfl ?_
      intro u _
      exact sum_all_prefix_levels n (fun j v => F (wordOnes u) j u v)

/-- Multiplicative separation of a test function, ready for a character
whose suffix frequency depends on the number of ones in the prefix. -/
theorem sum_level_split_mul (m n h : ℕ) (f : BWord (m+n) → ℂ)
    (g : BWord m → ℂ) (k : ℕ → BWord n → ℂ)
    (hf : ∀ u v, f (splitEquiv m n (u,v)) = g u * k (wordOnes u) v) :
    (∑ w ∈ prefixLevel (m+n) h, f w) =
      ∑ i ∈ range (h+1), (∑ u ∈ prefixLevel m i, g u) *
        (∑ v ∈ prefixLevel n (h-i), k i v) := by
  rw [sum_level_split_sub]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_mul]
  refine sum_congr rfl ?_
  intro u hu
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro v _
  rw [hf, (mem_filter.mp hu).2]

end CollatzRS20
