import CollatzFastShell.Spine.Generate

/-! Number of vertices in the depth-first expansion. We include the
    shortened EE leaf. This counts mathematical visits, not the cost
    of data-structure operations in a particular implementation. -/
namespace CollatzFastShell
set_option autoImplicit false

def visitsEE (child : ℕ → ℕ → ℕ) (N x d : ℕ) : ℕ :=
  if N ≤ 4*x then 1 else child (4*x) (min 32 (d+4))

def visits (N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0 => fun _ _ => 0
  | f+1 => fun x d =>
    let b := spare N 8 x
    if b = 0 ∨ d+2*b ≤ 14 then 1
    else
      let onEven := visitsEE (visits N f) N x d
      if x%9 = 2 ∧ 1 ≤ d then 1 + onEven + visits N f ((4*x-2)/3) (d-1)
      else if x%9 = 8 ∧ 3 ≤ d then 1 + onEven + visits N f ((2*x-1)/3) (d-3)
      else 1 + onEven

/-- At most two unary transitions are possible before a split or a leaf. -/
def slack (x d : ℕ) : ℕ :=
  if d < 3 then 3 else if x%9 = 5 then 4 else 5

theorem slack_lb (x d : ℕ) : 3 ≤ slack x d := by
  unfold slack
  split_ifs <;> omega

theorem slack_ub (x d : ℕ) : slack x d ≤ 5 := by
  unfold slack
  split_ifs <;> omega

theorem slack_unary {x d : ℕ} (rx : x%3 = 2)
    (a : ¬ (x%9 = 2 ∧ 1 ≤ d)) (b : ¬ (x%9 = 8 ∧ 3 ≤ d)) :
    1 + slack x d ≤ slack (4*x) (min 32 (d+4)) := by
  have hd : ¬ min 32 (d+4) < 3 := by omega
  by_cases small : d < 3
  · simp only [slack, if_pos small, if_neg hd]
    split <;> omega
  have r9 : x%9 = 5 := by
    have hu : (x%9)%3 = 2 :=
      (Nat.mod_mod_of_dvd x (show (3:ℕ) ∣ 9 by decide)).trans rx
    have classes : ∀ i : Fin 9, i.val % 3 = 2 →
        i.val = 2 ∨ i.val = 5 ∨ i.val = 8 := by decide
    rcases classes ⟨x%9, Nat.mod_lt _ (by decide)⟩ hu with h | h | h
    · exact (a ⟨h,by omega⟩).elim
    · exact h
    · exact (b ⟨h,by omega⟩).elim
  have he : (4*x)%9 = 2 := by
    rw [Nat.mul_mod, r9] <;> decide
  simp only [slack, if_neg small, if_neg hd, if_pos r9, he] <;> norm_num

def work (N : ℕ) : ℕ := if N ≤ 16 then 1 else visits N N 8 16

end CollatzFastShell
