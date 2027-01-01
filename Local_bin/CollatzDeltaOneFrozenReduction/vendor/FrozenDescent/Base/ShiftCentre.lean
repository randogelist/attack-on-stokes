/- Adapted from Level.Descent.Base.ShiftCentre by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Base.RivalBits

/-! Sliding odd counts on the shortcut clock and their centred affine equation. -/

@[expose] public section
open CollatzPosDens.Level.FixedTime CollatzLocal.Rival

namespace CollatzLocal.Slide

def X (x : ℕ) : ℕ := 2 * x + 1

def advance (x i : ℕ) : ℕ := tmap^[i] x

def B (x h i : ℕ) : ℕ := oddCount (advance x i) h

def high (x h c : ℕ) : Prop := ∀ i : ℕ, B x h i ≤ c

def level (x h c i : ℕ) : ℕ := 3 ^ (c - B x h i)

def Y (x h c i : ℕ) : ℕ := level x h c i * X (advance x (i + h))

def D (x h c i : ℕ) : ℕ := Y x h c i - X (advance x i)

variable (x i j h : ℕ)

theorem add : advance x (i + j) = advance (advance x i) j := by
  rw [Nat.add_comm]
  exact Function.iterate_add_apply tmap j i x

theorem step : 2 * X (advance x (i + 1)) =
    3 ^ (advance x i % 2) * X (advance x i) + 1 := by
  rw [add]
  generalize advance x i = y
  change 2 * X (tmap y) = _
  rcases Nat.mod_two_eq_zero_or_one y with e|e <;> simp [tmap, X, e] <;> omega

theorem joint : oddCount x (i + j) = oddCount x i + oddCount (advance x i) j := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    rw [← Nat.add_assoc, oddCount, ih, oddCount]
    change _ + advance x (i + j) % 2 = _ + (_ + advance (advance x i) j % 2)
    rw [add, Nat.add_assoc]

theorem slide : B x h (i + 1) + advance x i % 2 =
    B x h i + advance x (i + h) % 2 := by
  have e := joint x (i + 1) h
  rw [show i + 1 + h=i + h + 1 by omega, oddCount, joint x i h, oddCount] at e
  unfold B advance at *
  omega

theorem repeat_add {n : ℕ} (rep : advance x n = x) :
    advance x (i + n) = advance x i := by
  rw [Nat.add_comm, add, rep]

theorem repeated {n : ℕ} (rep : advance x n = x) (f : ℕ → ℕ) :
    f (advance x i) = f (advance x (i % n)) := by
  conv => lhs; rw [← Nat.mod_add_div i n]
  have w (z : ℕ) : advance x (i % n + n * z) = advance x (i % n) := by
    induction z with
    | zero => simp
    | succ z ih => rw [Nat.mul_succ, ← Nat.add_assoc, repeat_add x _ rep, ih]
  rw [w]

theorem up {c : ℕ} (hc : high x h c) :
    2 * Y x h c (i + 1) = 3 ^ (advance x i % 2) * Y x h c i + level x h c (i + 1) := by
  have s := slide x i h
  have k : c - B x h (i + 1) + advance x (i + h) % 2 =
      advance x i % 2 + (c - B x h i) := by
    have := hc (i + 1)
    have := hc i
    omega
  unfold Y level
  rw [show i + 1 + h=i + h + 1 by omega, mul_left_comm, step, mul_add, mul_one,
      ← mul_assoc, ← pow_add, k, pow_add, mul_assoc]

theorem Y_repeat {n c : ℕ} (rep : advance x n = x) :
    Y x h c (i + n) = Y x h c i := by
  unfold Y level B
  rw [repeat_add x _ rep, show i + n + h=i + h + n by omega, repeat_add x _ rep]

theorem growth :
    3 ^ oddCount x i * X x ≤ 2 ^ i * X (advance x i) := by
  induction i with
  | zero => simp [oddCount, advance]
  | succ i ih =>
    rw [pow_succ, mul_assoc, step, oddCount, pow_add]
    change 3 ^ oddCount x i * 3 ^ (advance x i % 2) * X x ≤ _
    calc
      _ = 3 ^ (advance x i % 2) * (3 ^ oddCount x i * X x) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ ih).trans (by rw [mul_left_comm]; gcongr; omega)

end CollatzLocal.Slide
