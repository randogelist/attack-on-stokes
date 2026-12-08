import Init.Data.Nat.Lemmas
import Init.Data.Nat.Dvd
import Init.Omega

/-!
Native trial primality and prime-power valuation. The prime cost is zero
at n = 0 and at nonprime bases, matching Nat.factorization. The reference
primality test scans proper divisors, while valuation strips one factor at
a time and stops on the first failure. No performance guarantee for large
prime bases; a faster verified primality implementation is separate.
No Mathlib import or research premise. Prepared source only.
-/

set_option autoImplicit false

namespace Zeta7Native

def noDivisorThrough (p : Nat) : Nat → Bool
  | 0 => true
  | d + 1 =>
      if 2 ≤ d + 1 ∧ d + 1 ∣ p then false
      else noDivisorThrough p d

theorem noDivisorThrough_eq_true (p m : Nat) :
    noDivisorThrough p m = true ↔
      ∀ d : Nat, d ≤ m → 2 ≤ d → ¬ d ∣ p := by
  induction m with
  | zero =>
      constructor
      · intro _ d hd h2
        omega
      · intro _
        rfl
  | succ m ih =>
      by_cases h : 2 ≤ m + 1 ∧ m + 1 ∣ p
      · rw [noDivisorThrough, if_pos h]
        constructor
        · intro hf
          cases hf
        · intro hall
          exact False.elim (hall (m + 1) (Nat.le_refl _) h.1 h.2)
      · rw [noDivisorThrough, if_neg h, ih]
        constructor
        · intro hall d hd h2 hdiv
          by_cases he : d = m + 1
          · subst d
            exact h ⟨h2, hdiv⟩
          · exact hall d (by omega) h2 hdiv
        · intro hall d hd h2
          exact hall d (Nat.le_trans hd (Nat.le_succ m)) h2

def isPrimeCore (p : Nat) : Bool :=
  if 2 ≤ p then noDivisorThrough p (p - 1) else false

theorem isPrimeCore_eq_true (p : Nat) :
    isPrimeCore p = true ↔
      2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → ¬ d ∣ p := by
  by_cases hp : 2 ≤ p
  · rw [isPrimeCore, if_pos hp, noDivisorThrough_eq_true]
    constructor
    · intro h
      exact ⟨hp, fun d hd hlt => h d (by omega) hd⟩
    · intro h d hd h2
      exact h.2 d h2 (by omega)
  · rw [isPrimeCore, if_neg hp]
    constructor
    · intro hf
      cases hf
    · intro h
      exact False.elim (hp h.1)

/-- Count consecutive exact divisions, stopping at the first nondivisor.
A separate theorem shows that fuel n suffices at every positive n. -/
def stripPowerCount (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
      if p ∣ n then (stripPowerCount p fuel (n / p)).succ else 0

/-- Exact bounded semantics, valid even for composite bases p > 1. -/
theorem le_stripPowerCount_iff (p fuel n e : Nat) (hp : 1 < p) (hn : 0 < n) :
    e ≤ stripPowerCount p fuel n ↔ e ≤ fuel ∧ p ^ e ∣ n := by
  induction fuel generalizing n e with
  | zero =>
      cases e with
      | zero => simp [stripPowerCount]
      | succ e => simp [stripPowerCount]
  | succ fuel ih =>
      cases e with
      | zero => simp [stripPowerCount]
      | succ e =>
          by_cases hd : p ∣ n
          · have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
            have hquot : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hd) hp0
            rw [stripPowerCount, if_pos hd, Nat.succ_le_succ_iff,
              ih (n / p) e hquot, Nat.succ_le_succ_iff,
              Nat.dvd_div_iff_mul_dvd hd, Nat.pow_succ']
          · rw [stripPowerCount, if_neg hd]
            constructor
            · intro he
              omega
            · intro h
              exact False.elim (hd (Nat.dvd_of_pow_dvd
                (Nat.succ_le_succ (Nat.zero_le e)) h.2))

theorem pow_dvd_exponent_lt (p n e : Nat) (hp : 1 < p) (hn : 0 < n)
    (hd : p ^ e ∣ n) : e < n :=
  Nat.lt_of_lt_of_le (Nat.lt_pow_self hp) (Nat.le_of_dvd hn hd)

theorem le_stripPowerCount_full_iff (p n e : Nat) (hp : 1 < p) (hn : 0 < n) :
    e ≤ stripPowerCount p n n ↔ p ^ e ∣ n := by
  rw [le_stripPowerCount_iff p n n e hp hn]
  exact ⟨fun h => h.2, fun hd =>
    ⟨Nat.le_of_lt (pow_dvd_exponent_lt p n e hp hn hd), hd⟩⟩

/-- Same zero/nonprime conventions as the original factorization cost. -/
def primeCostCore (n p : Nat) : Nat :=
  if n = 0 then 0
  else if isPrimeCore p = true then stripPowerCount p n n else 0

theorem primeCostCore_zero (p : Nat) : primeCostCore 0 p = 0 := by
  simp [primeCostCore]

theorem primeCostCore_of_not_prime (n p : Nat) (hp : isPrimeCore p ≠ true) :
    primeCostCore n p = 0 := by
  by_cases hn : n = 0 <;> simp [primeCostCore, hn, hp]

theorem le_primeCostCore_iff (n p e : Nat) (hn : 0 < n)
    (hp : isPrimeCore p = true) :
    e ≤ primeCostCore n p ↔ p ^ e ∣ n := by
  have hp2 := (isPrimeCore_eq_true p).mp hp
  have hp1 : 1 < p := hp2.1
  rw [primeCostCore, if_neg (Nat.ne_of_gt hn), if_pos hp]
  exact le_stripPowerCount_full_iff p n e hp1 hn

end Zeta7Native
