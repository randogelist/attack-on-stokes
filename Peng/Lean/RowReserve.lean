import Accounts
import Row

/-! A uniform quantitative reserve at every positive prefix length. -/
noncomputable section
namespace Peng.Critical
open Finset
namespace Row

theorem cr_one : cr 1 = 1 := by simp [cr]

theorem diag : T 1 1 ≤ -(11/100) := by
  have hc : cr 2 ^ 3 = 2 := by rw [cr_cube]; norm_num
  have hp := cr_pos (a := 2) (by decide)
  have hl : (100:ℝ)/63 ≤ cr 2 ^ 2 := by
    by_contra! hh
    have := pow_lt_pow_left₀ hh (sq_nonneg _) (by decide : (3:ℕ) ≠ 0)
    rw [← pow_mul, mul_comm 2 3, pow_mul, hc] at this
    norm_num at this
  unfold T K Q
  simp only [cr_one, Nat.cast_one, show 1+1 = (2:ℕ) by decide]
  field_simp
  linarith only [hl]

def amount (k : ℕ) : ℝ := if k = 1 then 31/100 else 3/50

theorem per_row (a k m : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) (hkm : k ≤ m) :
    (∑ b ∈ Icc (k+1) m, max (T a b) 0) +
    2 * (∑ b ∈ Icc 1 k, if a ≤ b ∧ k < a+b then max (T a b) 0 else 0)
      + amount k / k ≤ ∑ b ∈ Icc 1 k, if k < a+b then Q a b else 0 := by
  by_cases hk : k = 1
  · subst k
    have he : a = 1 := by omega
    subst a
    have h := tail_sum 1 1 m le_rfl le_rfl hkm
    have h' := capped (a := 1) (k := 1) le_rfl le_rfl
    have h'' := max_eq_right (show T 1 1 ≤ 0 by linarith [diag])
    simp [amount,h'',Q,cr_one]
    rw [cr_one] at h'
    linarith only [h,h']
  · apply le_trans _ (row_strengthened a k m ha hak hkm)
    apply add_le_add le_rfl
    have hp := cr_pos ha
    have hq := cr_pos (ha.trans hak)
    have hle := cr_le ha hak
    unfold amount
    rw [if_neg hk, ← cr_cube k]
    field_simp
    linarith only [hle]

variable {k N : ℕ}

theorem complete_gain (hs : ShellOK) (h2 : 2 ≤ k) (hk : k ≤ N) :
    box N (complete k) ≤ -(11/100) := by
  let R := Icc 1 N ×ˢ Icc 1 N
  let A := R.filter fun p => p.1 + p.2 ≤ k
  let B := (Icc 2 k).sigma fun c => Icc 1 (c-1)
  have he : (∑ p ∈ A, T p.1 p.2) = ∑ p ∈ B, T p.2 (p.1-p.2) := by
    refine sum_bij' (fun p _ => ⟨p.1+p.2,p.1⟩) (fun p _ => (p.2,p.1-p.2))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [A, R, B, mem_filter, mem_product, mem_Icc, mem_sigma] at *
      omega
    · intro p hp
      simp only [A, R, B, mem_filter, mem_product, mem_Icc, mem_sigma] at *
      omega
    · intro p hp
      simp
    · rintro ⟨c,a⟩ hp
      simp only [B, mem_sigma, mem_Icc] at hp
      simp [Nat.add_sub_of_le (show a ≤ c by omega)]
    · intro p _
      simp
  change (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, complete k a b) ≤ -(11/100)
  rw [← sum_product' (f := complete k)]
  unfold complete
  rw [← sum_filter]
  change (∑ p ∈ A, T p.1 p.2) ≤ -(11/100)
  rw [he]
  unfold B
  rw [sum_sigma]
  have hm : 2 ∈ Icc 2 k := mem_Icc.mpr ⟨le_rfl, h2⟩
  rw [← add_sum_erase _ _ hm]
  refine le_trans (add_le_add ?_ ?_) (add_zero (-(11/100):ℝ)).le
  · simpa using diag
  · exact sum_nonpos fun c hc => hs c (mem_Icc.mp (mem_of_mem_erase hc)).1

theorem budget_gain (h1 : 1 ≤ k) (hk : k ≤ N) :
    box N (fee k) + amount k ≤ box N (bank k) := by
  have cmp : box N (fee k) ≤ box N (fun a b => far k a b + 2 * direct k a b) := by
   calc
    _ ≤ box N (fun a b => far k a b + direct k a b + direct k b a) := by
      apply box_le
      intro a b ha _ hb _
      have hn := le_max_right (T a b) 0
      unfold fee direct far
      rw [T_symm a b]
      rw [Nat.add_comm b a]
      split_ifs <;> first | omega | linarith
    _ = box N (fun a b => far k a b + 2 * direct k a b) := by
      rw [box_add _ _ (fun a b => direct k b a), box_flip N (direct k), box_add, box_add,
        box_mul]
      ring
  refine le_trans (add_le_add cmp le_rfl) ?_
  have eq : (∑ a ∈ Icc 1 N, if a ≤ k then amount k / k else 0) = amount k := by
    have d : (Icc 1 N).filter (fun a => a ≤ k) = Icc 1 k := by
      ext a; simp only [mem_filter, mem_Icc]; omega
    rw [← sum_filter,d,sum_const,Nat.card_Icc,nsmul_eq_mul]
    simp
    field_simp
  rw [← eq]
  unfold box
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  by_cases h : a ≤ k
  · have fe : (Icc 1 N).filter (fun b => k < b) = Icc (k+1) N := by
      ext b; simp only [mem_filter, mem_Icc]; omega
    have de : (Icc 1 N).filter (fun b => b ≤ k) = Icc 1 k := by
      ext b; simp only [mem_filter, mem_Icc]; omega
    have he : ∀ (f : ℕ → ℝ), (∑ b ∈ Icc 1 N, if b ≤ k then f b else 0)
        = ∑ b ∈ Icc 1 k, f b := by
      intro f; rw [← sum_filter,de]
    rw [if_pos h,sum_add_distrib, ← mul_sum]
    simp only [far, direct, bank, h, true_and, ite_and]
    rw [← sum_filter, fe, he, he]
    simpa only [ite_and] using per_row a k N (mem_Icc.mp ha).1 h hk
  · simp [far,direct,bank,h]


end Row

theorem reserve (hs : ShellOK) {N k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ N) :
    2 * box N (fee k) + 9/20 + 3 * box N (complete k) ≤ 2 * box N (bank k) := by
  have hb := Row.budget_gain h1 hk
  unfold Row.amount at hb
  by_cases h : k = 1
  · rw [if_pos h] at hb
    linarith only [hb,box_complete hs hk]
  · rw [if_neg h] at hb
    linarith only [hb,Row.complete_gain hs (by omega) hk]

end Peng.Critical
