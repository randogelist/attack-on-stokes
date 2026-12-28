import Critical
import RowUpper
noncomputable section
namespace Peng.Critical
open Finset
variable {N k l m : ℕ}

def leak (k a b : ℕ) : ℝ :=
  if a ≤ k ∧ k < a+b then 1 / (2 * ((a+b:ℕ):ℝ)^2) else 0

def pot (k a b : ℕ) : ℝ := -(1/(2*((max k (a+b-1):ℕ):ℝ)))

theorem leak_le (hk : 1 ≤ k) (a b : ℕ) :
    leak k a b ≤ pot k a (b+1) - pot k a b := by
  have he : a+(b+1)-1 = a+b := by omega
  unfold pot leak
  rw [he]
  by_cases h : k < a+b
  · rw [max_eq_right (by omega : k ≤ a+b-1),max_eq_right h.le]
    have h1 : (1:ℝ) < ((a+b:ℕ):ℝ) := by exact_mod_cast (show 1 < a+b by omega)
    rw [Nat.cast_sub (show 1 ≤ a+b by omega),Nat.cast_one]
    have h2 : (0:ℝ) < ((a+b:ℕ):ℝ) - 1 := by linarith
    have h3 : (0:ℝ) < ((a+b:ℕ):ℝ) := by linarith
    split <;> field_simp <;> linarith
  · rw [max_eq_left (by omega : a+b-1 ≤ k),max_eq_left (by omega : a+b ≤ k)]
    simp [h]

theorem leak_total (h1 : 1 ≤ k) (hk : k ≤ N) : box N (leak k) ≤ 1/2 := by
  have hpos : (0:ℝ) < k := by positivity
  calc
    _ ≤ ∑ a ∈ Icc 1 N, if a ≤ k then 1/(2*(k:ℝ)) else 0 := by
      apply sum_le_sum
      intro a _
      by_cases h : a ≤ k
      · rw [if_pos h]
        apply (sum_le_sum (s := Icc 1 N) (fun b _ => leak_le h1 a b)).trans
        rw [sum_Icc_sub (h1.trans hk)]
        unfold pot
        rw [show max k (a+1-1) = k by omega]
        have hl : 0 ≤ 1 / (2 * ((max k (a+(N+1)-1):ℕ):ℝ)) := by positivity
        linarith
      · simp [leak,h]
    _ = _ := by
      have hh : (Icc 1 N).filter (fun a => a ≤ k) = Icc 1 k := by
        ext; simp only [mem_filter,mem_Icc]; omega
      rw [← sum_filter,hh,sum_const,Nat.card_Icc,nsmul_eq_mul]
      simp
      field_simp

theorem rect_tail (h1 : 1 ≤ k) (hkm : k ≤ m) (hm : m ≤ N) :
    rect N m k - rect N k k ≤ 9/4 := by
  have he : (Icc 1 N).filter (fun a => k < a ∧ a ≤ m) = Icc (k+1) m := by
    ext; simp only [mem_filter,mem_Icc]; omega
  have hf : (Icc 1 N).filter (fun b => b ≤ k) = Icc 1 k := by
    ext; simp only [mem_filter,mem_Icc]; omega
  refine le_trans (le_of_eq ?_) (tail_product h1 hkm hm)
  unfold rect box
  rw [← sum_sub_distrib,← he,← hf, sum_filter]
  apply sum_congr rfl; intro a _
  rw [← sum_sub_distrib, sum_filter]
  by_cases h : k < a ∧ a ≤ m
  · rw [if_pos h]
    apply sum_congr rfl; intro b _
    simp [gate,h.2,not_le.mpr h.1]
  · have eq : gate m a = gate k a := by
      unfold gate; split_ifs <;> first | omega | rfl
    simp [h,eq]

def KernelFloor : Prop := ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b →
    -(1:ℝ)/(2*((a+b:ℕ):ℝ)^2) ≤ T a b

theorem tri_lower (hf : KernelFloor) (hk : k ≤ l) (hl : l ≤ N)
    (h1 : 1 ≤ k) {j : ℕ} (hj : l ≤ j) (hm : l ≤ m) :
    rect N k l + rect N l k + box N (complete k) - 19/2 ≤ tri N k j m := by
  have cmp : box N (fun a b => W k l a b + complete k a b) ≤
      box N (fun a b => K a b * gate k a * gate j b * gate m (a+b)
        + bank l a b + bank l b a + leak k a b) := by
    apply box_le
    intro a b ha _ hb _
    have hq := Q_nn ha hb
    have hq' := Q_nn hb ha
    have hcb : 1 ≤ a+b := by omega
    have pa := cr_pos ha
    have pb := cr_pos hb
    have pc := cr_pos hcb
    have hn : 0 ≤ K a b * gate k a * gate j b * gate m (a+b) := by
      unfold K gate; split_ifs <;> positivity
    have hbank : 0 ≤ bank l a b := by unfold bank; split <;> linarith
    have hbank' : 0 ≤ bank l b a := by unfold bank; split <;> linarith
    have hz : 0 ≤ leak k a b := by unfold leak; split <;> positivity
    by_cases hc : a+b ≤ k
    · simp [W,gate,complete,hc,show a ≤ k by omega, show b ≤ l by omega,
        show b ≤ j by omega, show a+b ≤ m by omega, T]
      linarith
    rw [complete, if_neg hc, add_zero]
    by_cases hr : a ≤ k ∧ b ≤ l
    · have hbk := hr.1
      have hbl := hr.2
      simp only [W, gate, if_pos hbk, if_pos hbl, if_pos (show b ≤ j by omega), mul_one]
      by_cases h : a+b ≤ l
      · rw [if_pos (show a+b ≤ m by omega), mul_one, leak, if_pos ⟨hbk,lt_of_not_ge hc⟩]
        have := hf ha hb
        unfold T at this
        rw [neg_div] at this
        linarith
      · have hb1 : bank l a b = Q a b := if_pos ⟨by omega,hbl,by omega⟩
        have hb2 : bank l b a = Q b a := if_pos ⟨hbl,by omega,by omega⟩
        simp only [gate, if_pos hbk, if_pos (show b ≤ j by omega), mul_one] at hn
        linarith
    · have hw : W k l a b = 0 := by
        unfold W gate; split_ifs <;> first | omega | ring
      rw [hw]; linarith
  rw [box_add N (W k l), box_W, box_add, box_add, box_add,
    box_flip N (bank l)] at cmp
  unfold tri
  linarith only [cmp,box_bank_le hl,leak_total h1 (hk.trans hl)]

theorem ordered_upper (hf : KernelFloor)
    (hc : -(13:ℝ)/2 ≤ box N (complete k))
    (h1 : 1 ≤ k) (hl : k ≤ l) (hm : l ≤ m) (hN : m ≤ N) :
    mix N k l m ≤ 54 := by
  have x := tri_lower hf hl (hm.trans hN) h1 le_rfl hm
  have y := tri_lower hf hl (hm.trans hN) h1 hm le_rfl
  have z := tri_small N hl (hl.trans hm)
  unfold mix
  rw [ed_eq _ _ hm, ed_eq _ _ (hl.trans hm), ed_eq _ _ hl]
  linarith only [x,y,z,hc,rect_tail h1 (hl.trans hm) hN,
    box_bank_le (hl.trans (hm.trans hN))]

end Peng.Critical
