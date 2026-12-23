import RHRed.GIGAGP.M149Proof.Advance

/-! Exact finite progress through comparison and reset on every passing pair. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace GPArithmetic.M149.Machine

def pairCost (k : ℕ) := k + 2 + (k + 1) + 1
def clearCost (k y : ℕ) := 2 + (k + 3) + 1 + y

def cmpTime : ℕ → ℕ → ℕ → ℕ
  | 0, y, k => pairCost k + clearCost k (y - 1)
  | x + 1, y, k => pairCost k + 1 + cmpTime x (y - 1) (k + 2)

theorem cmpTime_pos (x y k : ℕ) : 0 < cmpTime x y k := by
  cases x <;> rw [cmpTime] <;> unfold pairCost <;> omega

theorem cancel_run (b : Bool) (k : ℕ) (l r : List Bool) :
    run (pairCost k) (atState 144 (true :: b :: l) (bits false k (true :: true :: r))) =
      atState 143 l (b :: bits false (k + 2) (true :: r)) := by
  unfold pairCost
  rw [run_add _ 1, run_add _ (k + 1), run_add k 2,
      right_run 144 false false (fun _ _ => rfl) k]
  change run 1 (run (k + 1) (atState 142 (bits false k (true :: b :: l))
    (false :: true :: r))) = _
  rw [left_run 142 false false (fun _ _ _ => rfl) k]
  rfl

theorem clear_run (k y : ℕ) (l r : List Bool) :
    run (clearCost k y) (atState 143 (true :: l)
      (false :: bits false (k + 2) (true :: bits true y (false :: r)))) =
    erased (k + 5 + y) l r := by
  unfold clearCost
  rw [run_add _ y, run_add _ 1, run_add 2 (k + 3)]
  change run y (run 1 (run (k + 3) (atState 146 (false :: l)
    (bits false (k + 3) (true :: bits true y (false :: r)))))) = _
  rw [right_run 146 false false (fun _ _ => rfl) (k + 3), bits_cons]
  change run y (atState 10 (bits false (k + 5) l) (bits true y (false :: r))) = _
  unfold erased
  rw [right_run 10 true false (fun _ _ => rfl) y, bits_join]

theorem compare_run (x y k : ℕ) (l r : List Bool) (h : x < y) :
    run (cmpTime x y k) (compareAt x y k l r) = erased (k + 4 + x + y) l r := by
  induction x generalizing y k with
  | zero =>
    cases y with
    | zero => omega
    | succ y =>
      rw [cmpTime, run_add (pairCost k)]
      change run (clearCost k y) (run (pairCost k)
        (atState 144 (true :: false :: true :: l)
          (bits false k (true :: true :: bits true y (false :: r))))) = _
      rw [cancel_run, clear_run, show k + 4 + 0 + (y + 1) = k + 5 + y by omega]
  | succ x ih =>
    cases y with
    | zero => omega
    | succ y =>
      rw [cmpTime, run_add (pairCost k + 1), run_add (pairCost k) 1]
      change run (cmpTime x y (k + 2)) (run 1 (run (pairCost k)
        (atState 144 (true :: true :: bits true x (false :: true :: l))
          (bits false k (true :: true :: bits true y (false :: r)))))) = _
      rw [cancel_run]
      change run (cmpTime x y (k + 2)) (compareAt x y (k + 2) l r) = _
      rw [ih y (k + 2) (by omega), show k + 4 + (x + 1) + (y + 1) = k + 2 + 4 + x + y by omega]

theorem flag_progress (X Y p : ℕ) (t : List Bool) (h : X ≤ Y) :
    ∃ k, run (k + 1) (flag X Y p t) =
      nextConfig (p + (1 + 4 + X + (Y + 1)) - 11) t := by
  let c := cmpTime X (Y + 1) 1
  have hc : 0 < c := cmpTime_pos _ _ _
  let r := true :: false :: true :: false :: t
  refine ⟨2 + (c - 1) + 26, ?_⟩
  rw [show 2 + (c - 1) + 26 + 1 = 2 + (c - 1) + 27 by omega,
    run_add _ 27, run_add 2 (c - 1)]
  change run 27 (run (c - 1 + 1) (compareAt X (Y + 1) 1 (bits false p []) r)) = _
  rw [show c - 1 + 1 = cmpTime X (Y + 1) 1 from Nat.sub_add_cancel hc,
    compare_run _ _ _ _ _ (by omega)]
  have he : erased (1 + 4 + X + (Y + 1)) (bits false p []) r =
      erased (p + (1 + 4 + X + (Y + 1))) [] r := by
    unfold erased
    rw [bits_join]
  rw [he]
  exact reprint _ t

theorem run_terminal (c : Config) (hc : c.state = none) (n : ℕ) : run n c = c := by
  have hs : step c = c := by simp [step, hc]
  induction n with
  | zero => rfl
  | succ n ih =>
    change run n (step c) = c
    rw [hs, ih]

theorem shorter_halt {c d : Config} {k t : ℕ}
    (h : run (k + 1) c = d) (hd : d.state ≠ none) (ht : (run t c).state = none) :
    ∃ u, u < t ∧ (run u d).state = none := by
  have hlt : k + 1 < t := by
    by_contra he
    have hh := run_terminal _ ht (k + 1 - t)
    rw [← run_add, Nat.add_sub_of_le (by omega : t ≤ k + 1), h] at hh
    exact hd (hh ▸ ht)
  refine ⟨t - (k + 1), by omega, ?_⟩
  rw [← h, ← run_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
  exact ht

#print axioms flag_progress

end GPArithmetic.M149.Machine
