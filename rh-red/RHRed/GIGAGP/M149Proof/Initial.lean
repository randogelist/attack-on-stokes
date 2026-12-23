import RHRed.GIGAGP.M149Proof.Comparison

/-!
The exact path to the comparison for (2, 0), followed by the path to
the start of (2, 2). State 135 is shared with other routines, so the
checkpoint includes both tape lists. Each short segment is verified
by definitional equality for the literal table. No external evaluator
is trusted.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace GPArithmetic.M149.Machine

private theorem extendPrefix {n : ℕ} {c : Config} (h : run n blank = c)
    (k : ℕ) {d : Config} (h' : run k c = d) : run (n + k) blank = d := by
  have add (a : ℕ) (u : Config) : run (a + k) u = run k (run a u) := by
    induction a generalizing u with
    | zero => rw [Nat.zero_add]; rfl
    | succ a ih =>
      rw [Nat.succ_add]
      exact ih (step u)
  rw [add, h, h']

private theorem pref45 : run 45 blank = firstPair :=
  extendPrefix printer 8 first_advance

private theorem pref77 : run 77 blank =
    atState 45 [true, true, false, true, true, true, true, false, false]
      [true, false, true, false, true, false, true, false, true, false, true, true, false, true] :=
  extendPrefix pref45 32 rfl

private theorem pref109 : run 109 blank =
    atState 49 [true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, true, true, false, false]
      [true, false, true, false, false, false] :=
  extendPrefix pref77 32 rfl

private theorem pref141 : run 141 blank =
    atState 76 [true, false, true, false, true, false, true, false, true, true, false, true, true, true, true, false, false]
      [false, true, true, false, true, true, true, false, false] :=
  extendPrefix pref109 32 rfl

private theorem pref173 : run 173 blank =
    atState 61 [true, false, true, false, true, false, true, true, false, true, true, true, true, false, false]
      [false, true, false, true, true, false, true, true, false, false, false] :=
  extendPrefix pref141 32 rfl

private theorem pref205 : run 205 blank =
    atState 62 [false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, true, true, false, false]
      [false, false, false] :=
  extendPrefix pref173 32 rfl

private theorem pref237 : run 237 blank =
    atState 137 [true, false, true, false, true, false, true, true, false, true, true, true, true, false, false]
      [false, true, false, true, true, false, true, false, false, false, false] :=
  extendPrefix pref205 32 rfl

private theorem pref269 : run 269 blank =
    atState 36 [true, false, true, false, true, false, true, false, true, true, false, true, true, true, true, false, false]
      [false, true, true, false, true, false, false, false, false] :=
  extendPrefix pref237 32 rfl

private theorem pref301 : run 301 blank =
    atState 46 [true, true, false, true, true, false, true, true, true, false, false]
      [false, true, false, true, false, true, false, true, true, false, true, false, false, false, false] :=
  extendPrefix pref269 32 rfl

private theorem pref333 : run 333 blank =
    atState 87 [false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, true, false, false]
      [false, true, false, false, false, false, false] :=
  extendPrefix pref301 32 rfl

private theorem pref365 : run 365 blank =
    atState 13 [false, true, false, true, false, true, true, false, true, true, true, false, false]
      [true, false, true, false, true, true, false, true, true, true, false, false, false] :=
  extendPrefix pref333 32 rfl

private theorem pref397 : run 397 blank =
    atState 62 [false, true, false, true, false, true, false, true, false, true, true, false, true, true, true, false, false]
      [true, true, false, true, true, false, false, false, false] :=
  extendPrefix pref365 32 rfl

private theorem pref429 : run 429 blank =
    atState 105 [true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, true, false, false]
      [false, true, false, false, false, false, false] :=
  extendPrefix pref397 32 rfl

private theorem pref461 : run 461 blank =
    atState 39 [false, true, false, true, true, false, true, true, true, false, false]
      [true, false, true, false, true, false, true, true, false, true, false, false, false, false, false] :=
  extendPrefix pref429 32 rfl

private theorem pref493 : run 493 blank =
    atState 38 [false, true, false, true, true, false, true, true, true, false, false]
      [true, false, true, false, true, false, true, true, false, true, false, false, false, false, false] :=
  extendPrefix pref461 32 rfl

private theorem pref525 : run 525 blank =
    atState 47 [true, false, true, false, true, false, true, true, false, true, true, false, false]
      [true, false, true, false, true, true, false, true, false, false, false, false, false] :=
  extendPrefix pref493 32 rfl

private theorem pref557 : run 557 blank =
    atState 50 [false, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, false]
      [true, true, false, false, false, false, false] :=
  extendPrefix pref525 32 rfl

private theorem pref589 : run 589 blank =
    atState 61 [true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, false]
      [true, false, true, true, true, false, false, false, false] :=
  extendPrefix pref557 32 rfl

private theorem pref621 : run 621 blank =
    atState 63 [true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, false]
      [false, false, false, false, false] :=
  extendPrefix pref589 32 rfl

private theorem pref653 : run 653 blank =
    atState 101 [true, false, true, false, true, true, false, true, true, false, false]
      [false, true, false, true, false, true, true, false, true, false, false, false, false, false, false] :=
  extendPrefix pref621 32 rfl

private theorem pref685 : run 685 blank =
    atState 39 [true, false, false]
      [true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, false, false, false, false] :=
  extendPrefix pref653 32 rfl

private theorem pref717 : run 717 blank =
    atState 37 [false]
      [false, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, false, false, false, false] :=
  extendPrefix pref685 32 rfl

private theorem pref749 : run 749 blank =
    atState 45 [true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false]
      [true, false, true, false, false, false, false, false, false] :=
  extendPrefix pref717 32 rfl

private theorem pref781 : run 781 blank =
    atState 91 [true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false]
      [true, false, false, false, false, false, false] :=
  extendPrefix pref749 32 rfl

private theorem pref813 : run 813 blank =
    atState 106 [true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false]
      [true, false, false, false, false, false, false] :=
  extendPrefix pref781 32 rfl

private theorem pref845 : run 845 blank =
    atState 13 [false, true, false, true, false, true, true, false, true, false, false]
      [true, false, true, false, true, true, false, true, false, false, false, false, false, false, false] :=
  extendPrefix pref813 32 rfl

private theorem pref877 : run 877 blank =
    atState 122 [true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false]
      [false, true, false, false, false, false, false, false, false] :=
  extendPrefix pref845 32 rfl

private theorem pref909 : run 909 blank =
    atState 148 [false, true, false, true, true, false, true, false, false]
      [true, false, true, false, true, false, true, true, false, true, false, false, false, false, false, false, false] :=
  extendPrefix pref877 32 rfl

private theorem pref941 : run 941 blank =
    atState 53 [true, false, false]
      [true, false, true, true, true, false, true, false, true, false, true, false, true, true, false, true, false, false, false, false, false, false, false] :=
  extendPrefix pref909 32 rfl

private theorem pref973 : run 973 blank =
    atState 103 [false, true, false, true, false, true, false, true, true, true, false, true, true, false, true]
      [true, true, false, true, false, false, false, false, false, false, false] :=
  extendPrefix pref941 32 rfl

private theorem pref1005 : run 1005 blank =
    atState 39 [true, true, false, true, true, false, true]
      [true, false, true, false, true, false, true, false, true, true, false, true, false, false, false, false, false, false, false] :=
  extendPrefix pref973 32 rfl

/-- The comparison has two bits on the left and three on the right. -/
theorem first_flag : run 1021 blank =
    flag 1 1 2 (true :: false :: true :: true :: false :: true :: bits false 7 []) :=
  extendPrefix pref1005 16 rfl

private theorem pref1057 : run 1057 blank =
    atState 19 [false]
      [false, true, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, false, false, false, false, false] :=
  extendPrefix first_flag 36 rfl

/-- After equality the physical machine starts the next diagonal. -/
theorem second_pair : run 1093 blank =
    atState 0 nextLeft (true :: true :: true :: false :: true :: true :: false :: true ::
      bits false 5 []) :=
  extendPrefix pref1057 36 rfl

#print axioms first_flag
#print axioms second_pair

end GPArithmetic.M149.Machine
