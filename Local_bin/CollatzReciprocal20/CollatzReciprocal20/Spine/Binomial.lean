import CollatzReciprocal20.Spine.OffsetMoment

/-!
The moment generating function is taken on actual reverse words.
Each level is charged only its own mass. The strict rational comparisons
give a geometric factor independent of the level, so any fixed power
of the word length can be absorbed.
-/

set_option maxHeartbeats 4000000

namespace CollatzRS20
open Finset

/-- The counting-measure generating function for the number of ones. -/
theorem bxm_word_weight (a : ℝ) (t : ℕ) :
    (∑ w : BWord t, a ^ wordOnes w) = (1+a) ^ t := by
  induction t with
  | zero => simp [wordOnes, prefixCard]
  | succ t ih =>
    have he : (∑ w : BWord (t+1), a ^ wordOnes w) =
        ∑ p : Fin 2 × BWord t, a ^ wordOnes (prefixCons p.1 p.2) :=
      ((prefixEquiv t).sum_comp (fun w : BWord (t+1) => a ^ wordOnes w)).symm
    rw [he, Fintype.sum_prod_type, Fin.sum_univ_two, ← sum_add_distrib,
      pow_succ (1+a) t, ← ih, sum_mul]
    refine sum_congr rfl ?_
    intro w _
    change a ^ wordOnes (prefixCons 0 w) + a ^ wordOnes (prefixCons 1 w) = _
    have hc (b : Fin 2) : wordOnes (prefixCons b w) = wordOnes w + b.val := by
      rw [wordOnes, prefixCons_tail, prefixCons_head]
    rw [hc 0, hc 1]
    change a ^ (wordOnes w + 0) + a ^ (wordOnes w + 1) = _
    rw [Nat.add_zero, pow_succ]
    ring

theorem bxm_level_weight (a : ℝ) (ha : 0 ≤ a) (t h : ℕ) :
    ((prefixLevel t h).card : ℝ) * a ^ h ≤ (1+a) ^ t := by
  calc
    _ = ∑ _w ∈ prefixLevel t h, a ^ h := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ w ∈ prefixLevel t h, a ^ wordOnes w := by
      refine sum_congr rfl ?_
      intro w hw
      rw [(mem_filter.mp hw).2]
    _ ≤ ∑ w : BWord t, a ^ wordOnes w :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => pow_nonneg ha _)
    _ = _ := bxm_word_weight a t

/-- A rational threshold n/d works in either direction by choosing
a base above or below one. This statement requires no roots of reals. -/
theorem bxm_weight_decay (A d n : ℕ) (a : ℝ) (hd : d ≠ 0) (ha : 0 < a)
    (hs : (1+a)^d < 2^d * a^n) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ h : ℕ, a^(n*t) ≤ a^(h*d) →
      (t : ℝ)^A * (prefixLevel t h).card ≤ 2^t := by
  have hr : (1+a)^d / (2^d * a^n) < 1 := by
    rwa [div_lt_iff₀ (show 0 < 2^d * a^n by positivity), one_mul]
  have hlim := tendsto_pow_const_mul_const_pow_of_lt_one (A*d) (by positivity) hr
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.1
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨T, ?_⟩
  intro t ht h hh
  have hm : (t : ℝ)^(A*d) * ((1+a)^d)^t < (2^d * a^n)^t := by
    have hu : (t : ℝ)^(A*d) * ((1+a)^d / (2^d * a^n))^t < 1 := hT t ht
    rwa [div_pow, ← mul_div_assoc,
      div_lt_iff₀ (show 0 < (2^d * a^n)^t by positivity), one_mul] at hu
  refine le_of_pow_le_pow_left₀ hd (show 0 ≤ (2 : ℝ)^t by positivity) ?_
  refine le_of_mul_le_mul_right ?_ (show 0 < a^(n*t) by positivity)
  calc
    _ ≤ ((t : ℝ)^A * (prefixLevel t h).card)^d * a^(h*d) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = (t : ℝ)^(A*d) * (((prefixLevel t h).card : ℝ) * a^h)^d := by
      rw [mul_pow, mul_pow, pow_mul (t : ℝ) A d, pow_mul a h d, mul_assoc]
    _ ≤ (t : ℝ)^(A*d) * ((1+a)^t)^d :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (bxm_level_weight a ha.le t h) d) (by positivity)
    _ = (t : ℝ)^(A*d) * ((1+a)^d)^t := by
      rw [← pow_mul (1+a), Nat.mul_comm t d, pow_mul (1+a)]
    _ ≤ (2^d * a^n)^t := hm.le
    _ = (2^t : ℝ)^d * a^(n*t) := by
      rw [mul_pow, ← pow_mul (2 : ℝ) d t, Nat.mul_comm d t, pow_mul (2 : ℝ), pow_mul a]

/-- A uniform two-sided binomial bound for individual discarded levels. -/
theorem bxm_binomial (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t h : ℕ, 51*t < 100*h ∨ 10*h < 3*t →
      (t : ℝ)^A * (prefixLevel t h).card ≤ C * 2^t := by
  obtain ⟨U,hU⟩ := bxm_weight_decay A 100 51 (26/25) (by decide)
    (by norm_num) (by norm_num)
  obtain ⟨V,hV⟩ := bxm_weight_decay A 10 3 (1/2) (by decide)
    (by norm_num) (by norm_num)
  let T := max U V
  refine ⟨1 + (T : ℝ)^A, by positivity, ?_⟩
  intro t h hh
  by_cases ht : T ≤ t
  · have hs : (t : ℝ)^A * (prefixLevel t h).card ≤ 2^t := by
      rcases hh with hu | hv
      · apply hU t ((le_max_left U V).trans ht) h
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      · apply hV t ((le_max_right U V).trans ht) h
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact hs.trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
  · have hc : (prefixLevel t h).card ≤ 2^t := by
      rw [← prefixCard t, ← card_univ]
      exact card_le_card (subset_univ _)
    have hpow : (t : ℝ)^A ≤ (T : ℝ)^A :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show t ≤ T by omega)) _
    exact mul_le_mul (hpow.trans (le_add_of_nonneg_left zero_le_one))
      (by exact_mod_cast hc) (by positivity) (by positivity)

end CollatzRS20
