import RHRed.GIGAGP.M149Proof.Comparison

/-! Exact step counts for the two branches of the physical next-pair operation. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace GPArithmetic.M149.Machine

theorem run_add (a b : ℕ) (c : Config) :
    run (a + b) c = run b (run a c) := by
  induction a generalizing c with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; exact ih (step c)

theorem right_run (s : State) (b w : Bool)
    (h : ∀ l r, step (atState s l (b :: r)) = atState s (w :: l) r)
    (n : ℕ) (l r : List Bool) :
    run n (atState s l (bits b n r)) = atState s (bits w n l) r := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    change run n (step (atState s l (b :: bits b n r))) = _
    rw [h, ih, bits_cons]

theorem left_run (s : State) (b w : Bool)
    (h : ∀ (l r : List Bool) (x : Bool),
      step (atState s (x :: l) (b :: r)) = atState s l (x :: w :: r))
    (n : ℕ) (x : Bool) (l r : List Bool) :
    run (n + 1) (atState s (bits b n (x :: l)) (b :: r)) =
      atState s l (x :: bits w (n + 1) r) := by
  induction n generalizing r with
  | zero => exact h l r x
  | succ n ih =>
    change run (n + 1) (step (atState s (b :: bits b n (x :: l)) (b :: r))) = _
    rw [h, ih, bits_cons]

/-- The suffix consists of runs of lengths n+1, q and 1, plus z blanks. -/
def pairRight (q n z : ℕ) : List Bool :=
  bits true (n + 1) (false :: bits true q (false :: true :: bits false z []))

def nextPair (q n p z : ℕ) : Config := nextConfig p (pairRight q n z)
def prep (q n p z : ℕ) : Config := atState 0 (nextLeft ++ bits false p []) (pairRight q n z)

theorem firstPair_eq : firstPair = prep 2 0 0 0 := by rfl

theorem positive_transfer (n : ℕ) (l r : List Bool) :
    run (2 * n + 8) (atState 22 (false :: l) (bits true (n + 2) (false :: r))) =
      atState 0 (false :: l) (bits true (n + 1) (false :: true :: r)) := by
  rw [show 2 * n + 8 = 2 + n + 4 + (n + 1) + 1 by omega,
      run_add _ 1, run_add _ (n + 1), run_add _ 4, run_add 2 n]
  have hs : run 2 (atState 22 (false :: l) (bits true (n + 2) (false :: r))) =
      atState 35 (true :: true :: false :: l) (bits true n (false :: r)) := by rfl
  rw [hs, right_run 35 true true (fun _ _ => rfl) n, bits_cons, bits_cons]
  have he : run 4 (atState 35 (bits true (n + 2) (false :: l)) (false :: r)) =
      atState 32 (bits true n (false :: l)) (true :: false :: true :: r) := by rfl
  rw [he, left_run 32 true true (fun _ _ _ => rfl) n]
  rfl

theorem positive_advance (q n p z : ℕ) :
    run (2 * n + 8) (nextPair q (n + 1) p z) = prep (q + 1) n p z := by
  exact positive_transfer n (nextLeft.tail ++ bits false p [])
    (bits true q (false :: true :: bits false z []))

/-- The two blanks consumed beyond the p marker may be implicit. -/
theorem reset_tail (q z : ℕ) (l : List Bool) :
    run 10 (atState 17 (bits true (q + 2) (false :: l))
      (false :: true :: bits false z [])) =
      atState 32 (bits true q (false :: l))
        (true :: false :: true :: true :: false :: true :: bits false (z - 2) []) := by
  cases z with
  | zero => rfl
  | succ z => cases z <;> rfl

theorem zero_transfer (q z : ℕ) (l : List Bool) :
    run (2 * q + 14) (atState 22 (false :: l) (pairRight q 0 z)) =
      atState 0 (false :: l) (pairRight 2 q (z - 2)) := by
  rw [show 2 * q + 14 = 2 + q + 10 + (q + 1) + 1 by omega,
      run_add _ 1, run_add _ (q + 1), run_add _ 10, run_add 2 q]
  have hs : run 2 (atState 22 (false :: l) (pairRight q 0 z)) =
      atState 17 (true :: true :: false :: l)
        (bits true q (false :: true :: bits false z [])) := by rfl
  rw [hs, right_run 17 true true (fun _ _ => rfl) q, bits_cons, bits_cons,
    reset_tail, left_run 32 true true (fun _ _ _ => rfl) q]
  rfl

theorem zero_advance (q p z : ℕ) :
    run (2 * q + 14) (nextPair q 0 p z) = prep 2 q p (z - 2) := by
  exact zero_transfer q z (nextLeft.tail ++ bits false p [])

#print axioms positive_advance
#print axioms zero_advance

end GPArithmetic.M149.Machine
