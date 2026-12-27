import EmporerAllDimensions.DimensionFractal.Spine.Core
import Mathlib.Logic.Function.Iterate

/-!
# Transfer operators on coefficient rows

On a row indexed by powers of a formal variable, `X` multiplies by that
variable and `Q` multiplies by one plus the variable. Prefix summation
solves the coefficient equation for division by one minus the variable.
All identities through `difference_del` hold over the natural numbers.
-/

set_option autoImplicit false

namespace EmporerAllDimensions.DimensionFractal.Transfer

abbrev Row := ℕ → ℕ

def impulse : ℕ → ℕ
  | 0 => 1
  | _ + 1 => 0

def ones : Row := fun _ => 1

def X (f : Row) : ℕ → ℕ
  | 0 => 0
  | n + 1 => f n

def Q (f : Row) : Row := fun n => f n + X f n

def prefixSum (f : Row) : ℕ → ℕ
  | 0 => f 0
  | n + 1 => prefixSum f n + f (n + 1)

def step (f : Row) : Row := prefixSum (Q f)

def difference (g : Row) : Row := fun n => g n - X g n

theorem prefix_spec (f : Row) (n : ℕ) :
    prefixSum f n = X (prefixSum f) n + f n := by
  cases n with
  | zero => exact (Nat.zero_add (f 0)).symm
  | succ n => rfl

/-- This characterization of (I-X)⁻¹ avoids subtraction on arbitrary rows. -/
theorem prefix_unique (f g : Row) :
    g = prefixSum f ↔ ∀ n, g n = X g n + f n := by
  constructor
  · intro h
    rw [h]
    exact prefix_spec f
  · intro h
    funext n
    induction n with
    | zero => simpa only [X, Nat.zero_add, prefixSum] using h 0
    | succ n ih =>
      calc
        g (n + 1) = g n + f (n + 1) := h (n + 1)
        _ = prefixSum f (n + 1) := by rw [ih, prefixSum]

/-- On the image of prefix summation, natural subtraction is exact. -/
theorem difference_prefixSum (f : Row) : difference (prefixSum f) = f := by
  funext n
  change prefixSum f n - X (prefixSum f) n = f n
  rw [prefix_spec f n, Nat.add_sub_cancel_left]

theorem prefix_impulse : prefixSum impulse = ones := by
  symm
  apply (prefix_unique impulse ones).2
  intro n
  cases n <;> rfl

theorem prefix_add (f g : Row) :
    prefixSum (fun n => f n + g n) = fun n => prefixSum f n + prefixSum g n := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixSum, ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem prefix_X (f : Row) : prefixSum (X f) = X (prefixSum f) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    change prefixSum (X f) n + f n = prefixSum f n
    rw [ih]
    exact (prefix_spec f n).symm

theorem Q_prefixSum : Function.Commute Q prefixSum := by
  intro f
  change (fun n => prefixSum f n + X (prefixSum f) n) =
    prefixSum (fun n => f n + X f n)
  rw [prefix_add f (X f), prefix_X]

/-- The moving-basis row is the impulse after m applications of I+X. -/
theorem Q_row (m n : ℕ) : (Q^[m]) impulse n = Nat.choose m n := by
  induction m generalizing n with
  | zero => cases n <;> rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply' Q m]
    cases n with
    | zero => simp only [Q, X, ih, Nat.add_zero, Nat.choose_zero_right]
    | succ n =>
      simp only [Q, X, ih, Nat.choose_succ_succ, Nat.add_comm]

theorem step_del (m : ℕ) : step (del m) = del (m + 1) := by
  funext n
  induction n with
  | zero =>
    change del m 0 + 0 = del (m + 1) 0
    simp only [Nat.add_zero, del_zero_right]
  | succ n ih =>
    change step (del m) n + (del m (n + 1) + del m n) = del (m + 1) (n + 1)
    rw [ih, del_succ_succ, Nat.add_assoc]

/-- Starting with the constant row, one step applies (I-X)⁻¹(I+X). -/
theorem step_rows (m : ℕ) : (step^[m]) ones = del m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply' step m, ih, step_del]

theorem step_row (m n : ℕ) : (step^[m]) ones n = del m n :=
  congrFun (step_rows m) n

/-- Collect all prefix factors, including the one generating the initial row. -/
theorem factor_step (m : ℕ) :
    (step^[m]) ones = (prefixSum^[m + 1]) ((Q^[m]) impulse) := by
  induction m with
  | zero => exact prefix_impulse.symm
  | succ m ih =>
    rw [Function.iterate_succ_apply' step m, ih]
    change prefixSum (Q ((prefixSum^[m + 1]) ((Q^[m]) impulse))) =
      (prefixSum^[(m + 1) + 1]) ((Q^[m + 1]) impulse)
    rw [Q_prefixSum.iterate_right (m + 1) ((Q^[m]) impulse),
      Function.iterate_succ_apply' prefixSum (m + 1),
      Function.iterate_succ_apply' Q m]

theorem resolvent_rows (m : ℕ) :
    (prefixSum^[m + 1]) ((Q^[m]) impulse) = del m :=
  (factor_step m).symm.trans (step_rows m)

/-- The nth coefficient of (1+X)^m / (1-X)^(m+1) is the Delannoy entry. -/
theorem resolvent_row (m n : ℕ) :
    (prefixSum^[m + 1]) ((Q^[m]) impulse) n = del m n :=
  congrFun (resolvent_rows m) n

/-- Consecutive differences recover the moving row from the fixed row. -/
theorem difference_del (m n : ℕ) :
    (difference^[m + 1]) (del m) n = Nat.choose m n := by
  have inv : Function.LeftInverse difference prefixSum := difference_prefixSum
  rw [← resolvent_rows m, inv.iterate (m + 1) ((Q^[m]) impulse), Q_row]

theorem P_row (m n : ℕ) :
    ((Q^[m]) impulse n : ZMod 3) = P m n := by
  simp only [Q_row, P]

theorem D_row (m n : ℕ) :
    ((prefixSum^[m + 1]) ((Q^[m]) impulse) n : ZMod 3) = D m n := by
  simp only [resolvent_row, D]

end EmporerAllDimensions.DimensionFractal.Transfer
