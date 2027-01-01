-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import Level.FixedTime.Word
import CollatzPosDens.Maps.CollatzOfInverse
import Mathlib.Order.Preorder.Finite

/-!
# Future minima of an escaping odd orbit

Along an injective accelerated orbit, each bounded interval has a last
visit if it has any visit. The minimum after that visit is at most twice
the last visited value. The final two lemmas transfer convergence and
repetition from odd accelerated starts to all positive ordinary starts.
-/

@[expose] public section
namespace CollatzLocal.Passage

open CollatzPosDens

/-- An odd unit modulo three that is minimal in its own forward orbit. -/
def Bottom (b : ℕ) : Prop :=
  Odd b ∧ ¬ 3 ∣ b ∧ ∀ i : ℕ, b ≤ collatzAccel^[i] b

private theorem odd_iterate {x : ℕ} (hx : Odd x) (i : ℕ) : Odd (collatzAccel^[i] x) := by
  cases i with
  | zero => exact hx
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact odd_collatzAccel _

private theorem unit_step (x : ℕ) : ¬ 3 ∣ collatzAccel x := by
  intro h
  have hd := dvd_mul_of_dvd_right h (2 ^ padicValNat 2 (3 * x + 1))
  rw [two_pow_mul_collatzAccel] at hd
  omega

private theorem step_le_double {x : ℕ} (hx : Odd x) : collatzAccel x ≤ 2 * x := by
  have he := two_pow_mul_collatzAccel x
  generalize padicValNat 2 (3 * x + 1) = v at he
  have hv : 2 ≤ 2 ^ v := by
    cases v with
    | zero =>
      rw [pow_zero, one_mul] at he
      have ho := odd_collatzAccel x
      rw [Nat.odd_iff] at hx ho
      omega
    | succ v =>
      rw [pow_succ]
      have := Nat.two_pow_pos v
      omega
  have := Nat.mul_le_mul_right (collatzAccel x) hv
  have hpos := hx.pos
  omega

/-- Taking the minimum after at least one step ensures the unit condition,
even when the initial odd number is divisible by three. -/
private theorem future_bottom {x : ℕ} (hx : Odd x) :
    ∃ i : ℕ, collatzAccel^[i + 1] x ≤ 2 * x ∧ Bottom (collatzAccel^[i + 1] x) := by
  classical
  have hex : ∃ b : ℕ, ∃ i : ℕ, collatzAccel^[i + 1] x = b := ⟨collatzAccel x, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec hex
  refine ⟨i, ?_, odd_iterate hx _, ?_, ?_⟩
  · rw [hi]
    exact le_trans (Nat.find_min' hex ⟨0, rfl⟩) (step_le_double hx)
  · rw [Function.iterate_succ_apply']
    exact unit_step _
  · intro j
    rw [← Function.iterate_add_apply, hi]
    exact Nat.find_min' hex ⟨j + i, by rw [Nat.add_assoc]⟩

/-- Every dyadic interval above the starting point of an injective
accelerated orbit contains a future minimum. -/
theorem after_escape {x : ℕ} (hx : Odd x)
    (hd : ∀ i j : ℕ, collatzAccel^[i] x = collatzAccel^[j] x → i = j)
    {m : ℕ} (hm : x ≤ m) : ∃ b, m < b ∧ b ≤ 2 * m ∧ Bottom b := by
  let f : ℕ → ℕ := fun i => collatzAccel^[i] x
  have hinj : Function.Injective f := fun {i j} => hd i j
  have hfin : (f ⁻¹' Set.Iic m).Finite := (Set.finite_Iic m).preimage hinj.injOn
  obtain ⟨j, hj, hlast⟩ := hfin.exists_maximal ⟨0, hm⟩
  change collatzAccel^[j] x ≤ m at hj
  obtain ⟨i, hle, hb⟩ := future_bottom (odd_iterate hx j)
  refine ⟨_, ?_, hle.trans (Nat.mul_le_mul_left 2 hj), hb⟩
  rw [← Function.iterate_add_apply]
  apply lt_of_not_ge
  intro h
  have : i + 1 + j ≤ j := hlast h (by omega)
  omega

/-- Any failure of accelerated convergence forces a minimum greater than one. -/
theorem bottom_of_failure {x : ℕ} (hx : Odd x) (h : ∀ i : ℕ, collatzAccel^[i] x ≠ 1) :
    ∃ b, 1 < b ∧ Bottom b := by
  obtain ⟨i, -, hb⟩ := future_bottom hx
  exact ⟨_, lt_of_le_of_ne hb.1.pos (h (i + 1)).symm, hb⟩

/-- Lifting the path preserves a positive elapsed time for a nonempty path. -/
private theorem lift_time {x : ℕ} (hx : Odd x) (i : ℕ) :
    ∃ k : ℕ, i ≤ k ∧ collatz^[k] x = collatzAccel^[i] x := by
  induction i generalizing x with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ i ih =>
    obtain ⟨k, hk, he⟩ := ih (odd_collatzAccel x)
    have hv := two_pow_mul_collatzAccel x
    generalize padicValNat 2 (3 * x + 1) = v at hv
    refine ⟨k + (v + 1), by omega, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_succ_apply, collatz_of_odd hx,
      ← hv, collatz_iterate_two_pow_mul, he, Function.iterate_succ_apply]

/-- Strip initial factors of two, then lift the accelerated path to one. -/
theorem ordinary_reaches_of_accel
    (h : ∀ x : ℕ, Odd x → ∃ i : ℕ, collatzAccel^[i] x = 1) :
    ∀ x : ℕ, 0 < x → ∃ i : ℕ, collatz^[i] x = 1 := by
  intro x hx
  obtain ⟨k, y, hy, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  obtain ⟨i, hi⟩ := h y hy
  obtain ⟨a, -, ha⟩ := lift_time hy i
  exact ⟨a + k, by rw [Function.iterate_add_apply, collatz_iterate_two_pow_mul, ha, hi]⟩

/-- Lift the initial segment and the positive return segment separately. -/
theorem ordinary_repeat_of_accel
    (h : ∀ x : ℕ, Odd x → ∃ i j : ℕ, i < j ∧ collatzAccel^[i] x = collatzAccel^[j] x) :
    ∀ x : ℕ, 0 < x → ∃ i j : ℕ, i < j ∧ collatz^[i] x = collatz^[j] x := by
  intro x hx
  obtain ⟨k, y, hy, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  obtain ⟨i, j, hij, he⟩ := h y hy
  obtain ⟨a, -, ha⟩ := lift_time hy i
  obtain ⟨d, hd, hd'⟩ := lift_time (odd_iterate hy i) (j - i)
  refine ⟨a + k, d + (a + k), by omega, ?_⟩
  rw [Function.iterate_add_apply collatz d, Function.iterate_add_apply collatz a,
    collatz_iterate_two_pow_mul, ha, hd', ← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
  exact he

end CollatzLocal.Passage
end
