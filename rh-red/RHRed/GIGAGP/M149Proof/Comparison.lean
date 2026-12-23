import RHRed.GIGAGP.M149Proof.Machine

/-!
The comparison at physical state 135. Each deletion removes one bit of
the right block before attempting a deletion on the left. The surviving
right bit in the equality case starts the reset path, not the halt path.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace GPArithmetic.M149.Machine

def bits (b : Bool) : ℕ → List Bool → List Bool
  | 0, l => l
  | n + 1, l => b :: bits b n l

theorem bits_cons (b : Bool) (n : ℕ) (l : List Bool) :
    bits b n (b :: l) = bits b (n + 1) l := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons b) ih

theorem bits_join (b : Bool) (u v : ℕ) (l : List Bool) :
    bits b u (bits b v l) = bits b (v + u) l := by
  induction u with
  | zero => rfl
  | succ u ih => exact congrArg (List.cons b) ih

theorem scanRight (s : State) (b w : Bool)
    (h : ∀ l r, step (atState s l (b :: r)) = atState s (w :: l) r)
    (n : ℕ) (l r : List Bool) :
    Halts (atState s l (bits b n r)) ↔ Halts (atState s (bits w n l) r) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    change Halts (atState s l (b :: bits b n r)) ↔ _
    rw [halts_step (atState s l _), h, ih, bits_cons]

theorem scanLeft (s : State) (b w : Bool)
    (h : ∀ (l r : List Bool) (x : Bool),
      step (atState s (x :: l) (b :: r)) = atState s l (x :: w :: r))
    (n : ℕ) (x : Bool) (l r : List Bool) :
    Halts (atState s (bits b n (x :: l)) (b :: r)) ↔
      Halts (atState s l (x :: bits w (n + 1) r)) := by
  induction n generalizing r with
  | zero =>
    change Halts (atState s (x :: l) (b :: r)) ↔ Halts (atState s l (x :: w :: r))
    rw [halts_step (atState s (x :: l) _), h]
  | succ n ih =>
    change Halts (atState s (b :: bits b n (x :: l)) (b :: r)) ↔ _
    rw [halts_step (atState s (b :: _) _), h, ih, bits_cons]

/-- At the beginning of a cancellation the two positive run lengths
are x+1 and y+1. The scanned gap has length k. -/
def compareAt (x y k : ℕ) (l r : List Bool) : Config :=
  atState 144 (bits true (x + 1) (false :: true :: l))
    (bits false k (bits true (y + 1) (false :: r)))

def erased (length : ℕ) (l r : List Bool) : Config :=
  atState 10 (bits false length l) (false :: r)

theorem last_right_bit (x k : ℕ) (l r : List Bool) :
    Halts (compareAt x 0 k l r) := by
  unfold compareAt
  refine (scanRight 144 false false (fun _ _ => rfl) k _ _).mpr ?_
  exact ⟨2, rfl⟩

theorem cancel_pair (b : Bool) (k : ℕ) (l r : List Bool) :
    Halts (atState 144 (true :: b :: l) (bits false k (true :: true :: r))) ↔
      Halts (atState 143 l (b :: bits false (k + 2) (true :: r))) := by
  refine (scanRight 144 false false (fun _ _ => rfl) k _ _).trans ?_
  refine (halts_run 2 _).trans ?_
  change Halts (atState 142 (bits false k (true :: b :: l)) (false :: true :: r)) ↔ _
  refine (scanLeft 142 false false (fun _ _ _ => rfl) k true (b :: l) (true :: r)).trans ?_
  exact halts_step _

theorem clear_remaining (k y : ℕ) (l r : List Bool) :
    Halts (atState 143 (true :: l)
      (false :: bits false (k + 2) (true :: bits true y (false :: r)))) ↔
    Halts (erased (k + 5 + y) l r) := by
  refine (halts_run 2 _).trans ?_
  change Halts (atState 146 (false :: l)
    (bits false (k + 3) (true :: bits true y (false :: r)))) ↔ _
  refine (scanRight 146 false false (fun _ _ => rfl) (k + 3) _ _).trans ?_
  rw [bits_cons]
  refine (halts_step _).trans ?_
  change Halts (atState 10 (bits false (k + 5) l) (bits true y (false :: r))) ↔ _
  refine (scanRight 10 true false (fun _ _ => rfl) y _ _).trans ?_
  unfold erased
  rw [bits_join]

theorem compare_iff (x y k : ℕ) (l r : List Bool) :
    Halts (compareAt x y k l r) ↔
      y ≤ x ∨ (x < y ∧ Halts (erased (k + 4 + x + y) l r)) := by
  induction x generalizing y k with
  | zero =>
    cases y with
    | zero => exact iff_of_true (last_right_bit 0 k l r) (Or.inl (Nat.zero_le _))
    | succ y =>
      refine (cancel_pair false k (true :: l) (bits true y (false :: r))).trans ?_
      refine (clear_remaining k y l r).trans ?_
      rw [show k + 4 + 0 + (y + 1) = k + 5 + y by omega]
      simp
  | succ x ih =>
    cases y with
    | zero => exact iff_of_true (last_right_bit _ k l r) (Or.inl (Nat.zero_le _))
    | succ y =>
      refine (cancel_pair true k (bits true x (false :: true :: l))
        (bits true y (false :: r))).trans ?_
      refine (halts_step _).trans ?_
      change Halts (compareAt x y (k + 2) l r) ↔ _
      rw [ih, Nat.succ_le_succ_iff, Nat.succ_lt_succ_iff,
        show k + 4 + (x + 1) + (y + 1) = k + 2 + 4 + x + y by omega]

/-- The suffix following y begins with the singleton a and h runs.
The remaining tape t starts with n. The padding p is immaterial. -/
def flag (X Y p : ℕ) (t : List Bool) : Config :=
  atState 135 (false :: bits true (X + 1) (false :: true :: bits false p []))
    (bits true (Y + 2) (false :: true :: false :: true :: false :: t))

def nextConfig (p : ℕ) (t : List Bool) : Config :=
  atState 22 (nextLeft ++ bits false p []) t

private theorem printL (s u : State) (w : Bool)
    (h : transition s false = ⟨w, false, some u⟩) (p : ℕ) (r : List Bool) :
    step (atState s (bits false p []) (false :: r)) =
      atState u (bits false (p - 1) []) (false :: w :: r) := by
  cases p <;> simp [step, atState, h, bits]

private theorem printR (s u : State) (b : Bool)
    (h : transition s b = ⟨b, true, some u⟩) (l r : List Bool) :
    step (atState s l (b :: r)) = atState u (b :: l) r := by
  simp [step, atState, h]

private theorem run_one (n : ℕ) (c : Config) : run (n + 1) c = run n (step c) := rfl

/-- At each of the eleven left moves the tape supplies an explicit
or implicit zero. The sixteen right moves leave the suffix unchanged. -/
theorem reprint (p : ℕ) (t : List Bool) :
    run 27 (erased p [] (true :: false :: true :: false :: t)) = nextConfig (p - 11) t := by
  unfold erased
  rewrite [run_one 26, printL 10 11 false rfl]
  rewrite [run_one 25, printL 11 12 true rfl]
  rewrite [run_one 24, printL 12 13 false rfl]
  rewrite [run_one 23, printL 13 14 true rfl]
  rewrite [run_one 22, printL 14 15 true rfl]
  rewrite [run_one 21, printL 15 16 false rfl]
  rewrite [run_one 20, printL 16 17 true rfl]
  rewrite [run_one 19, printL 17 18 true rfl]
  rewrite [run_one 18, printL 18 19 true rfl]
  rewrite [run_one 17, printL 19 20 true rfl]
  rewrite [run_one 16, printL 20 21 true rfl]
  rewrite [run_one 15, printR 21 27 false rfl]
  rewrite [run_one 14, printR 27 27 true rfl]
  rewrite [run_one 13, printR 27 27 true rfl]
  rewrite [run_one 12, printR 27 27 true rfl]
  rewrite [run_one 11, printR 27 27 true rfl]
  rewrite [run_one 10, printR 27 27 true rfl]
  rewrite [run_one 9, printR 27 26 false rfl]
  rewrite [run_one 8, printR 26 26 true rfl]
  rewrite [run_one 7, printR 26 26 true rfl]
  rewrite [run_one 6, printR 26 25 false rfl]
  rewrite [run_one 5, printR 25 25 true rfl]
  rewrite [run_one 4, printR 25 24 false rfl]
  rewrite [run_one 3, printR 24 24 true rfl]
  rewrite [run_one 2, printR 24 23 false rfl]
  rewrite [run_one 1, printR 23 23 true rfl]
  rewrite [run_one 0, printR 23 22 false rfl]
  simp only [Nat.sub_sub] <;> rfl

/-- Exactly the strict reversal halts here. Otherwise the routine
resets the counters and reaches state 22 on the unchanged n,b,p suffix. -/
theorem flag_iff (X Y p : ℕ) (t : List Bool) :
    Halts (flag X Y p t) ↔
      Y < X ∨ (X ≤ Y ∧ Halts (nextConfig (p + (1 + 4 + X + (Y + 1)) - 11) t)) := by
  refine (halts_run 2 _).trans ?_
  let r := true :: false :: true :: false :: t
  change Halts (step (compareAt X (Y + 1) 1 (bits false p []) r)) ↔ _
  refine (halts_step _).symm.trans ?_
  rw [compare_iff]
  have h : erased (1 + 4 + X + (Y + 1)) (bits false p []) r =
      erased (p + (1 + 4 + X + (Y + 1))) [] r := by
    unfold erased
    rw [bits_join]
  rw [h, halts_run 27 (erased _ [] r)]
  dsimp only [r]
  rw [reprint,
    show (Y + 1 ≤ X) = (Y < X) from propext (by omega),
    show (X < Y + 1) = (X ≤ Y) from propext (by omega)]

#print axioms flag_iff

end GPArithmetic.M149.Machine
