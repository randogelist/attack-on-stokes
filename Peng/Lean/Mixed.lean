import Accounts

/-! Symmetric mixed deficits for three truncated powers. -/
noncomputable section
namespace Peng.Critical
open Finset
def gate (k n : ℕ) : ℝ := if n ≤ k then 1 else 0
def rect (N k l : ℕ) := box N (fun a b => Q a b * gate k a * gate l b)
def tri (N k l m : ℕ) :=
  box N (fun a b => K a b * gate k a * gate l b * gate m (a+b))
def ed (N k l m : ℕ) :=
  box N (fun a b => Q a b * gate k a * gate l b * gate m b)

def mix (N k l m : ℕ) :=
  2 * (ed N k l m + ed N l k m + ed N m k l) -
   (tri N k l m + tri N k m l + tri N l m k)

variable {N k l m : ℕ}

theorem tri_symm (N k l m) : tri N l k m = tri N k l m := by
  unfold tri
  rw [← box_flip N (fun a b => K a b * gate k a * gate l b * gate m (a+b))]
  congr 1
  funext a b
  rw [K_symm a b, Nat.add_comm b a]
  ring

theorem ed_symm (N k l m) : ed N k m l = ed N k l m := by
  unfold ed; congr 1; funext a b; ring

theorem ed_eq (N k) (h : l ≤ m) : ed N k l m = rect N k l := by
  unfold ed rect; congr 1; funext a b
  by_cases h' : b ≤ l
  · simp [gate,h', h'.trans h]
  · simp [gate,h']

theorem rect_mono (N) (hk : k ≤ m) (l) : rect N k l ≤ rect N m l := by
  apply box_le
  intro a b ha _ hb _
  have := Q_nn ha hb
  unfold gate
  split_ifs <;> first | omega | simp_all only [mul_zero,mul_one,le_refl] 

def W (k l a b : ℕ) := (Q a b + Q b a) * gate k a * gate l b

theorem box_W (N k l) : box N (W k l) = rect N k l + rect N l k := by
  unfold rect
  rw [← box_flip N (fun a b => Q a b * gate l a * gate k b), ← box_add]
  congr 1
  funext a b; unfold W; ring

theorem tri_le (N) (hkl : k ≤ l) (hkm : k ≤ m) :
    tri N k l m ≤ rect N k (min l m) + rect N (min l m) k +
      box N (complete k) + box N (fee k) := by
  rw [← box_W, ← box_add, ← box_add]
  apply box_le
  intro a b ha _ hb _
  have q := Q_nn ha hb
  have q' := Q_nn hb ha
  have ht := le_max_left (T a b) 0
  have hn := le_max_right (T a b) 0
  have he : T a b = K a b - Q a b - Q b a := rfl
  by_cases h : a+b ≤ k
  · simp only [gate,W,complete,fee, if_pos h, if_pos (show a ≤ k by omega),
      if_pos (show b ≤ l by omega), if_pos (show b ≤ min l m by omega),
      if_pos (show a+b ≤ m by omega), if_neg (show ¬(a ≤ k ∧ k < a+b) by omega)]
    linarith
  by_cases g : a ≤ k ∧ b ≤ l ∧ a+b ≤ m
  · have := g.1
    simp [W, gate, complete, fee, h, g.1, g.2.1, g.2.2, lt_of_not_ge h,
      show b ≤ min l m by omega]
    linarith
  have hz : K a b * gate k a * gate l b * gate m (a+b) = 0 := by
    unfold gate; split_ifs <;> first | omega | ring
  rw [hz]
  simp only [complete, if_neg h, add_zero]
  have hw : 0 ≤ W k (min l m) a b := by
    unfold W gate; split_ifs <;> positivity
  exact add_nonneg hw (by unfold fee; split <;> linarith)

theorem tri_small (N) (hkl : k ≤ l) (hkm : k ≤ m) :
    tri N l m k + 2 * box N (bank k) =
        rect N k k + rect N k k + box N (complete k) := by
  rw [← box_W, two_mul, ← box_flip N (bank k), box_flip N (bank k)]
  have he : box N (bank k) + box N (bank k) =
      box N (fun a b => bank k a b + bank k b a) := by
    rw [box_add, box_flip N (bank k)]
  unfold tri
  rw [he, ← box_add, ← box_add]
  congr 1
  funext a b
  by_cases h : a+b ≤ k
  · simp [W,gate,bank,complete,T,h,not_lt.mpr h,show a ≤ k by omega,show b ≤ k by omega,
      show a ≤ l by omega, show b ≤ m by omega, Nat.add_comm b a]
  · simp [W,gate,bank,complete,h,lt_of_not_ge h, Nat.add_comm b a]
    split_ifs <;> first | omega | ring

theorem ordered (hs : ShellOK) (hr : RowOK) (hk : k ≤ N)
    (hl : k ≤ l) (hm : l ≤ m) : 0 ≤ mix N k l m := by
  have x := tri_le N hl (hl.trans hm)
  have y := tri_le N (hl.trans hm) hl
  rw [min_eq_left hm] at x
  rw [min_eq_right hm] at y
  have z := tri_small N hl (hl.trans hm)
  unfold mix
  rw [ed_eq _ _ hm, ed_eq _ _ (hl.trans hm), ed_eq _ _ hl]
  linarith only [x,y,z,box_complete hs hk,box_budget hr hk,rect_mono N (hl.trans hm) k]

theorem mix12 (N k l m) : mix N l k m = mix N k l m := by
  unfold mix
  rw [ed_symm N m k l, tri_symm N k l m]; ring
theorem mix23 (N k l m) : mix N k m l = mix N k l m := by
  unfold mix
  rw [ed_symm N k l m, tri_symm N l m k]; ring

theorem mix_nonneg (hs : ShellOK) (hr : RowOK) (hk : k ≤ N) (hl : l ≤ N)
    (hm : m ≤ N) : 0 ≤ mix N k l m := by
  rcases le_total k l with h|h
  · rcases le_total l m with g|g
    · exact ordered hs hr hk h g
    rw [mix23 N k m l]
    rcases le_total k m with j|j
    · exact ordered hs hr hk j g
    rw [mix12 N m k l]
    exact ordered hs hr hm j h
  · rw [mix12 N l k m]
    rcases le_total k m with g|g
    · exact ordered hs hr hl h g
    rw [mix23 N l m k]
    rcases le_total l m with j|j
    · exact ordered hs hr hl j g
    rw [mix12 N m l k]
    exact ordered hs hr hm j h

end Peng.Critical
