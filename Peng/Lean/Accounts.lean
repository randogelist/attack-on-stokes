import CriticalBase

/-! Exact finite cancellation and charging incomplete sums. -/
noncomputable section
namespace Peng.Critical
open Finset

def ShellOK : Prop := ∀ c : ℕ, 2 ≤ c → (∑ a ∈ Icc 1 (c-1), T a (c-a)) ≤ 0
def RowOK : Prop := ∀ a k m : ℕ, 1 ≤ a → a ≤ k → k ≤ m →
    (∑ b ∈ Icc (k+1) m, max (T a b) 0) +
    2 * (∑ b ∈ Icc 1 k, if a ≤ b ∧ k < a+b then max (T a b) 0 else 0)
     ≤ ∑ b ∈ Icc 1 k, if k < a+b then Q a b else 0

def box (N : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, f a b

variable {N k l m : ℕ}

theorem box_add (N) (f g : ℕ → ℕ → ℝ) :
    box N (fun a b => f a b + g a b) = box N f + box N g := by
  simp only [box, sum_add_distrib]

theorem box_sub (N) (f g : ℕ → ℕ → ℝ) :
    box N (fun a b => f a b - g a b) = box N f - box N g := by
  simp only [box, sum_sub_distrib]

theorem box_mul (N) (f : ℕ → ℕ → ℝ) (c : ℝ) :
    box N (fun a b => c * f a b) = c * box N f := by
  simp only [box, mul_sum]

theorem box_flip (N) (f : ℕ → ℕ → ℝ) :
    box N (fun a b => f b a) = box N f := sum_comm

theorem box_le {f g : ℕ → ℕ → ℝ}
    (h : ∀ a b, 1 ≤ a → a ≤ N → 1 ≤ b → b ≤ N → f a b ≤ g a b) :
    box N f ≤ box N g :=
  sum_le_sum fun a ha => sum_le_sum fun b hb => h a b
    (mem_Icc.mp ha).1 (mem_Icc.mp ha).2 (mem_Icc.mp hb).1 (mem_Icc.mp hb).2

theorem K_symm (a b) : K b a = K a b := by
  unfold K
  rw [Nat.add_comm b a]
  ring

theorem T_symm (a b) : T b a = T a b := by
  unfold T
  rw [K_symm]
  ring

theorem Q_nn {a b} (ha : 1 ≤ a) (hb : 1 ≤ b) : 0 ≤ Q a b := by
  have := cr_pos ha
  have := cr_pos hb
  unfold Q
  positivity

def complete (k a b : ℕ) := if a+b ≤ k then T a b else 0

theorem box_complete (hs : ShellOK) (hk : k ≤ N) :
    box N (complete k) ≤ 0 := by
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
  change (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, complete k a b) ≤ 0
  rw [← sum_product' (f := complete k)]
  unfold complete
  rw [← sum_filter]
  change (∑ p ∈ A, T p.1 p.2) ≤ 0
  rw [he]
  unfold B
  rw [sum_sigma]
  exact sum_nonpos fun c hc => hs c (mem_Icc.mp hc).1

def fee (k a b : ℕ) :=
  if a ≤ k ∧ k < a+b then max (T a b) 0 else 0
def bank (k a b : ℕ) :=
  if a ≤ k ∧ b ≤ k ∧ k < a+b then Q a b else 0
def direct (k a b : ℕ) :=
  if a ≤ k ∧ b ≤ k ∧ a ≤ b ∧ k < a+b then max (T a b) 0 else 0
def far (k a b : ℕ) :=
  if a ≤ k ∧ k < b then max (T a b) 0 else 0

theorem box_budget (hr : RowOK) (hk : k ≤ N) :
    box N (fee k) ≤ box N (bank k) := by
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
    _ ≤ _ := by
      unfold box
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
        rw [sum_add_distrib, ← mul_sum]
        simp only [far, direct, bank, h, true_and, ite_and]
        rw [← sum_filter, fe, he, he]
        simpa only [ite_and] using hr a k N (mem_Icc.mp ha).1 h hk
      · simp [far,direct,bank,h]

end Peng.Critical
