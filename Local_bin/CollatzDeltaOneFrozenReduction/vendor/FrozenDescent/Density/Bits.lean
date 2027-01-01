/- Adapted from Level.Descent.Density.Bits by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Base.ShiftCentre
public import Mathlib.Data.Nat.ModEq

/-! Parity prefixes that never fall to a prescribed slope. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzLocal.Rival CollatzLocal.Slide

/-- The first n running odd counts are strictly above the line of slope p/q. -/
def Above (p q n x : ℕ) : Prop := ∀ j, 0 < j → j ≤ n → p * j < q * oddCount x j

instance instAbove (p q n x : ℕ) : Decidable (Above p q n x) :=
  decidable_of_iff (∀ j < n, p * (j+1) < q * oddCount x (j+1)) (by
    constructor
    · rintro h (_|j) hj hn
      · omega
      · exact h j (by omega)
    · intro h j hj
      exact h (j+1) (by omega) (by omega))

def ballot (p q n : ℕ) : Finset ℕ := (range (2 ^ n)).filter (Above p q n)

variable {p q n x y k : ℕ}

theorem above_step :
    Above p q (n+1) x ↔ Above p q n x ∧ p * (n+1) < q * oddCount x (n+1) := by
  constructor
  · exact fun h => ⟨fun j hj hle => h j hj (by omega), h (n+1) (by omega) le_rfl⟩
  · rintro ⟨h,e⟩ j hj hle
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact e
    · exact h j hj (by omega)

theorem count_period (x n j : ℕ) (hj : j ≤ n) : oddCount (x + 2 ^ n) j = oddCount x j := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add]
  suffices ∀ u : ℕ, oddCount (x + 2 ^ j * u) j = oddCount x j from this _
  intro u
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, (address _ _).2, ih]

theorem above_period (x n : ℕ) : Above p q n (x + 2 ^ n) ↔ Above p q n x := by
  constructor <;> intro h j hj hle <;> specialize h j hj hle <;>
    rw [count_period x n j hle] at * <;> exact h

theorem count_step (x n : ℕ) :
    oddCount (x + 2 ^ n) (n+1) =
    oddCount x n + (1 - advance x n % 2) := by
  rw [oddCount, (address x n).1, (address x n).2]
  have he : 3 ^ oddCount x n % 2 = 1 := by
    exact Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
  unfold advance
  omega

/-- Count the two extensions of each surviving address in either order. -/
theorem branches {M : Type*} [AddCommMonoid M] (p q n : ℕ) (f : ℕ → M) :
    ∑ x ∈ ballot p q (n+1), f (oddCount x (n+1)) =
      ∑ x ∈ ballot p q n, ((if p * (n+1) < q * oddCount x n then f (oddCount x n) else 0) +
        (if p * (n+1) < q * (oddCount x n + 1) then f (oddCount x n + 1) else 0)) := by
  rw [ballot, sum_filter, pow_succ, Nat.mul_two, sum_range_add, ← sum_add_distrib, ballot,
    sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [Nat.add_comm (2 ^ n)]
  simp only [above_step, above_period, count_step]
  rw [oddCount]
  rcases Nat.mod_two_eq_zero_or_one (advance x n) with he|he <;>
    unfold advance at * <;> by_cases h : Above p q n x <;> simp [he, h, add_comm]

end CollatzLocal.Descent
end
