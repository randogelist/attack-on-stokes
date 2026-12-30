import Mathlib
import CollatzAP

/-! Common definitions and dyadic lifting. This module keeps the histogram
estimate independent of the record and summability arguments. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CollatzRS20
open Finset CollatzAP
open scoped Classical

/-- Number of odd inputs strictly before time `t`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, n => oddCount t n + orbit t n % 2

theorem oddCount_le (t n : ℕ) : oddCount t n ≤ t := by
  induction t with
  | zero => simp [oddCount]
  | succ t ih =>
    change oddCount t n + orbit t n % 2 ≤ t + 1
    omega

private theorem shortcut_add_twice (x q : ℕ) :
    H (x + 2 * q) = H x + 3 ^ (x % 2) * q := by
  by_cases hx : x % 2 = 0
  · have hy : (x + 2 * q) % 2 = 0 := by omega
    simp only [H, hx, hy, if_true, pow_zero, one_mul]
    omega
  · have hx' : x % 2 = 1 := by omega
    have hy : (x + 2 * q) % 2 = 1 := by omega
    simp only [H, hx', hy, Nat.one_ne_zero, if_false, pow_one]
    omega

/-- Two starts in the same parity class have a precise affine separation. -/
theorem oddCount_lift (j n q : ℕ) :
    oddCount j (n + 2 ^ j * q) = oddCount j n ∧
    orbit j (n + 2 ^ j * q) = orbit j n + 3 ^ (oddCount j n) * q := by
  induction j generalizing q with
  | zero => simp [oddCount, orbit]
  | succ j ih =>
    obtain ⟨hc, ho⟩ := ih (2 * q)
    have hq : 2 ^ (j + 1) * q = 2 ^ j * (2 * q) := by
      rw [pow_succ, Nat.mul_assoc]
    have hs : 3 ^ (oddCount j n) * (2 * q) = 2 * (3 ^ (oddCount j n) * q) := by
      ring
    have hr : (orbit j n + 2 * (3 ^ (oddCount j n) * q)) % 2 = orbit j n % 2 := by
      omega
    rw [hq]
    constructor
    · simp only [oddCount, hc, ho, hs, hr]
    · simp only [orbit, oddCount, ho, hs, shortcut_add_twice, pow_add]
      ring

def depth (j : ℕ) : ℕ := 2^j / 4
def precision (j : ℕ) : ℕ := 2 ^ (100010*j)
def period (t : ℕ) := 3 * 2^t
def stride (h : ℕ) := 3 * 3^h
def tag (t a : ℕ) := orbit t a % stride (oddCount t a)

noncomputable def testSum (t : ℕ) (p : ℕ → Prop) (W : ℕ → ℕ → ℕ) :=
  ∑ i ∈ range (period t),
    if p (i+1) then W (oddCount t (i+1)) (tag t (i+1)) else 0

def classTwo (a : ℕ) : Prop := a % 3 = 2
def allStarts (_ : ℕ) : Prop := True

/-- BXM in a bounded integer test formulation at a single depth. -/
def LiftTest (t D : ℕ) : Prop :=
  ∀ L : ℕ, ∀ W : ℕ → ℕ → ℕ, (∀ h v, W h v ≤ L) →
    3 * D * testSum t classTwo W ≤ D * testSum t allStarts W + L * 2^t

/-- Only the indicated precision on the dyadic sequence is needed. -/
def DyadicLifts : Prop :=
  ∃ J : ℕ, ∀ j ≥ J, LiftTest (depth j) (precision j)

noncomputable def bit (p : Prop) : ℕ := if p then 1 else 0

theorem bit_le (p : Prop) : bit p ≤ 1 := by
  unfold bit
  split <;> decide

end CollatzRS20
