import CollatzDeltaOne.ShortCut.Average.Spine.Window
import CollatzDeltaOne.ShortCut.Average.Spine.CountTail
import CollatzDeltaOne.ShortCut.Average.Spine.OffsetTail

/-! A purely finite proof of the seed inequality. Compare fair words
of length 8q-1 to the first hits at lengths t < 8q. Only the upper
bound on the size of their union is needed. -/
namespace CollatzDeltaOne.ShortCut.Average
open Finset CollatzUniformPrefixBound
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

private def countLoss {n : ℕ} (p : ℕ) (w : Word n) : ℝ :=
  if p+radius ≤ 2*wt (suffix w p) ∨ 2*wt (suffix w p)+radius ≤ p then 1 else 0

private def offsetLoss {n : ℕ} (w : Word n) : ℝ :=
  if 8*2^n < offset w then 1 else 0

private def credit (b k : ℕ) {n : ℕ} (w : Word n) : ℝ :=
  ∑ t ∈ Ico k (n+1), if suffix w t ∈ seedWords b k t then (1:ℝ) else 0

private theorem countLoss_sum {n p : ℕ} (hp : p ≤ n) (hn : 500*n ≤ radius^2) :
    (∑ w : Word n, countLoss p w) ≤ (2:ℝ)^n * (1/500) := by
  have hd : 0 < radius := by norm_num [radius]
  have hc : (500:ℝ) * (p:ℝ) ≤ (radius:ℝ)^2 := by
    exact_mod_cast (Nat.mul_le_mul_left 500 hp).trans hn
  have hr : (0:ℝ) < radius := Nat.cast_pos.mpr hd
  have he : (p:ℝ) / (radius:ℝ)^2 ≤ 1/500 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 500)]
    linarith only [hc]
  unfold countLoss
  rw [sum_suffix hp (fun v => if p+radius ≤ 2*wt v ∨ 2*wt v+radius ≤ p
      then (1:ℝ) else 0)]
  calc
    _ ≤ (2:ℝ)^(n-p) * (2^p * ((p:ℝ) / (radius:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (count_bad p radius hd) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hp]
      exact mul_le_mul_of_nonneg_left he (by positivity)

private theorem credit_sum (n b k : ℕ) :
    2 * (∑ w : Word n, credit b k w) = (seedWeight b k (n+1) : ℝ) := by
  unfold credit seedWeight
  rw [sum_comm, mul_sum, Nat.cast_sum]
  refine sum_congr rfl fun t ht => ?_
  have htn : t ≤ n := Nat.le_of_lt_succ (mem_Ico.mp ht).2
  have hs : (∑ v : Word t, if v ∈ seedWords b k t then (1:ℝ) else 0) =
      ((seedWords b k t).card : ℝ) := by
    rw [← sum_filter]
    have hf : (univ.filter fun v => v ∈ seedWords b k t) = seedWords b k t := by
      ext v
      simp
    rw [hf, sum_const, nsmul_eq_mul, mul_one]
  rw [sum_suffix htn (fun v => if v ∈ seedWords b k t then (1:ℝ) else 0), hs,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show n+1-t = n-t+1 by omega, pow_succ]
  ring

private theorem covers {n b k l u : ℕ} (w : Word n) (hb : b ≤ k) (hk : 0 < k)
    (hl : l ≤ n) (hu : u ≤ n) (hel : l + radius = 2*b) (heu : u = 2*b + radius)
    (hen : 2*k + radius ≤ n) :
    1 ≤ credit b k w + countLoss l w + countLoss u w + countLoss n w + offsetLoss w := by
  have hc : 0 ≤ credit b k w := by
    unfold credit
    refine sum_nonneg fun t _ => ?_
    split <;> norm_num
  have hn (p : ℕ) : 0 ≤ countLoss p w := by unfold countLoss; split <;> norm_num
  have ho : 0 ≤ offsetLoss w := by unfold offsetLoss; split <;> norm_num
  by_cases hlo : wt (suffix w l) < b
  · by_cases hhi : b ≤ wt (suffix w u)
    · by_cases hw : k ≤ wt w
      · by_cases hz : offset w ≤ 8*2^n
        · obtain ⟨t,ht,hm⟩ := window_hit w hb hk hl hu hel.ge heu.le hlo hhi hw hz
          have hg : 1 ≤ credit b k w := by
            unfold credit
            have he : (if suffix w t ∈ seedWords b k t then (1:ℝ) else 0) = 1 :=
              if_pos hm
            exact he.ge.trans (single_le_sum (f := fun i =>
              if suffix w i ∈ seedWords b k i then (1:ℝ) else 0)
              (fun i _ => by split <;> norm_num) ht)
          linarith only [hg,hn l,hn u,hn n,ho]
        · have hz' : offsetLoss w = 1 := by unfold offsetLoss; exact if_pos (lt_of_not_ge hz)
          linarith only [hc,hn l,hn u,hn n,hz']
      · have ht : 2*wt (suffix w n)+radius ≤ n := by rw [suffix_self]; omega
        have hn' : countLoss n w = 1 := by unfold countLoss; exact if_pos (Or.inr ht)
        linarith only [hc,hn l,hn u,hn',ho]
    · have ht : 2*wt (suffix w u)+radius ≤ u := by omega
      have hu' : countLoss u w = 1 := by unfold countLoss; exact if_pos (Or.inr ht)
      linarith only [hc,hn l,hu',hn n,ho]
  · have ht : l+radius ≤ 2*wt (suffix w l) := by omega
    have hl' : countLoss l w = 1 := by unfold countLoss; exact if_pos (Or.inl ht)
    linarith only [hc,hl',hn u,hn n,ho]

private theorem finite_seed {n b k l u : ℕ} (hb : b ≤ k) (hk : 0 < k)
    (hl : l ≤ n) (hu : u ≤ n) (hel : l + radius = 2*b) (heu : u = 2*b + radius)
    (hen : 2*k + radius ≤ n) (hn : 500*n ≤ radius^2) :
    59 * 2^(n+1) ≤ 100 * seedWeight b k (n+1) := by
  have hc : (∑ _w : Word n, (1:ℝ)) ≤
      ∑ w : Word n, (credit b k w + countLoss l w + countLoss u w +
        countLoss n w + offsetLoss w) :=
    sum_le_sum fun w _ => covers w hb hk hl hu hel heu hen
  have hone : (∑ _w : Word n, (1:ℝ)) = (2:ℝ)^n := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
    simp [Word, Fintype.card_fun]
  rw [hone] at hc
  simp only [sum_add_distrib] at hc
  have hz : (∑ w : Word n, offsetLoss w) ≤ (2:ℝ)^n * (2/5) := offset_bad n
  have hg : (2:ℝ)^n * (297/500) ≤ ∑ w : Word n, credit b k w := by
    linarith only [hc, hz, countLoss_sum hl hn, countLoss_sum hu hn,
      countLoss_sum (le_refl n) hn]
  have hr : (59:ℝ) * 2^(n+1) ≤ 100 * (seedWeight b k (n+1) : ℝ) := by
    rw [pow_succ, ← credit_sum]
    linarith only [hg, show (0:ℝ) ≤ 2^n by positivity]
  exact_mod_cast hr

/-- All arithmetic on the large exponents is done before specialization. -/
theorem seed_count : SeedCount := by
  have he : 8*firstRank = (8*firstRank-1)+1 := by have := firstRank_pos; omega
  let P := fun m : ℕ => 59 * 2^m ≤ 100 * seedWeight (stopRank 0) firstRank m
  change P (8*firstRank)
  refine (congrArg P he).mpr ?_
  refine finite_seed (n := 8*firstRank-1) (k := firstRank) (b := stopRank 0)
    (l := 2*stopRank 0-radius) (u := 2*stopRank 0+radius)
    (stop_before 0).le firstRank_pos ?_ ?_ ?_ rfl ?_ ?_
  all_goals norm_num [stopRank, grid, firstRank, radius]

end
end CollatzDeltaOne.ShortCut.Average
