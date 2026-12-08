import Zeta7Native.FinitePolynomial_uncompiled
import Init.Data.Rat.Lemmas
import Init.Data.Nat.Lcm

/-!
N01: finite coefficient windows, exact LCM denominators, and coefficient
clearing over the Lean core. No real numbers or Mathlib imports.
Prepared source only; all results await the assigned native compiler.
-/

set_option autoImplicit false

namespace Zeta7Native

/-- Ascending list of the first n values of a coefficient function. -/
def coefficientWindow {α : Type} : Nat → (Nat → α) → List α
  | 0, _ => []
  | n + 1, f => f 0 :: coefficientWindow n (fun i => f (i + 1))

theorem coefficientWindow_length {α : Type} (n : Nat) (f : Nat → α) :
    (coefficientWindow n f).length = n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [coefficientWindow, ih]

theorem coefficient_window (n : Nat) (f : Nat → Int) (i : Nat) :
    coefficient (coefficientWindow n f) i = if i < n then f i else 0 := by
  induction n generalizing f i with
  | zero => simp [coefficientWindow, coefficient]
  | succ n ih =>
      cases i with
      | zero => simp [coefficientWindow, coefficient]
      | succ i =>
          simp [coefficientWindow, coefficient, ih, Nat.succ_lt_succ_iff]

/-- Exact common denominator, using LCM, not a product. -/
def commonDenominator : List Rat → Nat
  | [] => 1
  | r :: rs => Nat.lcm r.den (commonDenominator rs)

theorem commonDenominator_pos (rs : List Rat) : 0 < commonDenominator rs := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
      exact Nat.lcm_pos r.den_pos ih

theorem commonDenominator_dvd_iff (rs : List Rat) (d : Nat) :
    commonDenominator rs ∣ d ↔ ∀ r ∈ rs, r.den ∣ d := by
  induction rs with
  | nil => simp [commonDenominator]
  | cons r rs ih =>
      rw [commonDenominator, Nat.lcm_dvd_iff, ih]
      constructor
      · intro h q hq
        rcases List.mem_cons.mp hq with heq | hm
        · subst q
          exact h.1
        · exact h.2 q hm
      · intro h
        exact ⟨h r (List.mem_cons.mpr (Or.inl rfl)),
          fun q hq => h q (List.mem_cons.mpr (Or.inr hq))⟩

theorem commonDenominator_least (rs : List Rat) (d : Nat)
    (hd : 0 < d) (hall : ∀ r ∈ rs, r.den ∣ d) :
    commonDenominator rs ≤ d :=
  Nat.le_of_dvd hd ((commonDenominator_dvd_iff rs d).mpr hall)

/-- Finite prefix criterion used by the polynomial adapter. -/
theorem windowDenominator_dvd_iff (n : Nat) (f : Nat → Rat) (d : Nat) :
    commonDenominator (coefficientWindow n f) ∣ d ↔
      ∀ i : Nat, i < n → (f i).den ∣ d := by
  induction n generalizing f with
  | zero => simp [coefficientWindow, commonDenominator]
  | succ n ih =>
      rw [coefficientWindow, commonDenominator, Nat.lcm_dvd_iff, ih]
      constructor
      · intro h i hi
        cases i with
        | zero => exact h.1
        | succ i => exact h.2 i (Nat.lt_of_succ_lt_succ hi)
      · intro h
        exact ⟨h 0 (Nat.zero_lt_succ n),
          fun i hi => h (i + 1) (Nat.succ_lt_succ hi)⟩

private theorem rat_mul_den (r : Rat) : r * (r.den : Rat) = (r.num : Rat) := by
  have hd : (r.den : Rat) ≠ 0 :=
    fun h => r.den_nz (Rat.natCast_eq_zero_iff.mp h)
  have heq : (r.num : Rat) / (r.den : Rat) = r := by
    simpa only [Rat.divInt_eq_div, Rat.intCast_natCast] using Rat.num_divInt_den r
  calc
    r * (r.den : Rat) = ((r.num : Rat) / (r.den : Rat)) * (r.den : Rat) :=
      congrArg (fun q : Rat => q * (r.den : Rat)) heq.symm
    _ = (r.num : Rat) := Rat.div_mul_cancel hd

/-- Clearing a reduced rational denominator yields the exact numerator cast. -/
theorem intCast_num_mul_of_den_dvd (r : Rat) (d : Nat) (hden : r.den ∣ d) :
    ((((d : Rat) * r).num : Int) : Rat) = (d : Rat) * r := by
  obtain ⟨k, hk⟩ := hden
  have hprod : (d : Rat) * r = ((r.num * (k : Int) : Int) : Rat) := by
    calc
      (d : Rat) * r = ((r.den : Rat) * (k : Rat)) * r := by
        rw [hk, Rat.natCast_mul]
      _ = (r * (r.den : Rat)) * (k : Rat) := by
        rw [Rat.mul_comm ((r.den : Rat) * (k : Rat)) r, ← Rat.mul_assoc]
      _ = (r.num : Rat) * (k : Rat) := by rw [rat_mul_den]
      _ = ((r.num * (k : Int) : Int) : Rat) := by
        rw [Rat.intCast_mul, Rat.intCast_natCast]
  rw [hprod, Rat.num_intCast]

def clearCoefficients (rs : List Rat) : List Int :=
  rs.map (fun r => ((commonDenominator rs : Rat) * r).num)

end Zeta7Native
