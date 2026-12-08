import FactorExtrema
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-!
# Divisor-complement anti-equivalence

For a positive integer `n`, the map `d ↦ n / d` is an involution on the
finite divisor set and reverses divisibility.  This is the intrinsic source of
the min-factor / max-proper-factor duality.

Prepared source is universal and example-free. It is not a native work pass or
final certification claim.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace DivisorComplement

/-- The finite type of positive divisors represented by `Nat.divisors`. -/
abbrev Divisor (n : ℕ) := {d : ℕ // d ∈ n.divisors}

/-- Divisor complementation as an exact self-equivalence. -/
def complement {n : ℕ} (hn : n ≠ 0) : Divisor n ≃ Divisor n where
  toFun d := by
    refine ⟨n / d.1, ?_⟩
    exact Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2), hn⟩
  invFun d := by
    refine ⟨n / d.1, ?_⟩
    exact Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2), hn⟩
  left_inv d := by
    apply Subtype.ext
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors d.2) hn
  right_inv d := by
    apply Subtype.ext
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors d.2) hn

@[simp] theorem complement_apply {n : ℕ} (hn : n ≠ 0) (d : Divisor n) :
    (complement hn d : ℕ) = n / d.1 :=
  rfl

/-- Complement factors multiply back to `n`. -/
theorem divisor_mul_complement {n : ℕ} (hn : n ≠ 0) (d : Divisor n) :
    d.1 * (complement hn d).1 = n := by
  exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors d.2)

/-- Complementation is literally involutive. -/
theorem complement_involutive {n : ℕ} (hn : n ≠ 0) :
    Function.Involutive (complement hn) := by
  intro d
  exact (complement hn).symm_apply_apply d

/-- Divisor complementation reverses divisibility. -/
theorem complement_dvd_iff {n : ℕ} (hn : n ≠ 0)
    (d e : Divisor n) :
    (complement hn e).1 ∣ (complement hn d).1 ↔ d.1 ∣ e.1 := by
  change n / e.1 ∣ n / d.1 ↔ d.1 ∣ e.1
  constructor
  · intro h
    have h' : n / (n / d.1) ∣ n / (n / e.1) :=
      Nat.div_dvd_div_left
        (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2)) h
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors d.2) hn,
      Nat.div_div_self (Nat.dvd_of_mem_divisors e.2) hn] at h'
    exact h'
  · intro h
    exact Nat.div_dvd_div_left
      (Nat.dvd_of_mem_divisors e.2) h

/-- The bottom divisor is sent to the top divisor. -/
theorem complement_one {n : ℕ} (hn : n ≠ 0) :
    (complement hn ⟨1, Nat.one_mem_divisors.mpr hn⟩ : ℕ) = n := by
  simp [complement_apply]

/-- The top divisor is sent to the bottom divisor. -/
theorem complement_self {n : ℕ} (hn : n ≠ 0) :
    (complement hn ⟨n, Nat.mem_divisors_self n hn⟩ : ℕ) = 1 := by
  change n / n = 1
  exact Nat.div_self (Nat.pos_of_ne_zero hn)

/-- Least prime atom represented as an element of the divisor type. -/
def leastAtom {n : ℕ} (hn : 1 < n) : Divisor n :=
  ⟨n.minFac, Nat.mem_divisors.mpr ⟨Nat.minFac_dvd n, by omega⟩⟩

/-- Greatest prime atom represented as an element of the divisor type. -/
def greatestAtom {n : ℕ} (hn : 1 < n) : Divisor n :=
  ⟨maxPrimeFactor n,
    Nat.mem_divisors.mpr ⟨maxPrimeFactor_dvd hn, by omega⟩⟩

/-- Greatest coatom represented as an element of the divisor type. -/
def greatestCoatom {n : ℕ} (hn : 1 < n) : Divisor n :=
  ⟨maxProperFactor n,
    Nat.mem_divisors.mpr ⟨maxProperFactor_dvd n, by omega⟩⟩

/-- Least prime coatom represented as an element of the divisor type. -/
def leastCoatom {n : ℕ} (hn : 1 < n) : Divisor n :=
  ⟨leastPrimeCoatom n,
    Nat.mem_divisors.mpr ⟨leastPrimeCoatom_dvd hn, by omega⟩⟩

/-- Complement sends the least atom to the greatest coatom. -/
theorem complement_leastAtom {n : ℕ} (hn : 1 < n) :
    complement (by omega : n ≠ 0) (leastAtom hn) = greatestCoatom hn := by
  apply Subtype.ext
  rfl

/-- Complement sends the greatest atom to the least coatom. -/
theorem complement_greatestAtom {n : ℕ} (hn : 1 < n) :
    complement (by omega : n ≠ 0) (greatestAtom hn) = leastCoatom hn := by
  apply Subtype.ext
  rfl

/-- Bundled intrinsic self-duality statement. -/
def DivisorSelfDuality (n : ℕ) : Prop :=
  ∃ hn : n ≠ 0,
    Function.Involutive (complement hn) ∧
    (∀ d e : Divisor n,
      (complement hn e).1 ∣ (complement hn d).1 ↔ d.1 ∣ e.1)

/-- Every positive integer has the canonical divisor self-duality. -/
theorem DIVISOR_COMPLEMENT_SELF_DUALITY {n : ℕ} (hn : 0 < n) :
    DivisorSelfDuality n := by
  refine ⟨hn.ne', complement_involutive hn.ne', ?_⟩
  intro d e
  exact complement_dvd_iff hn.ne' d e

end DivisorComplement
end FactorExtrema
