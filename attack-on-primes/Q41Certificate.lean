import PrimeSeedAdmissibility
import Mathlib.Tactic.Linarith

/-! Q41 proof work check. Arithmetic tactics are confined to universally
quantified lemmas or small numerals. The fixed 136-million-bit seed is
introduced only by direct specialization of symbolic lemmas. -/

namespace PrimeSeedAdmissibility

def q41Candidate (p : ℕ) : ℕ := 82 * p + 1

/-- The multiplier-41 candidate for the fixed Mersenne seed. -/
abbrev q41 : ℕ := q41Candidate recordSeed

private theorem candidate_gt (p : ℕ) : p < q41Candidate p := by
  unfold q41Candidate
  omega

private theorem mersenne_ge_82 (n : ℕ) (hn : 7 ≤ n) : 82 ≤ mersenne n :=
  le_trans (by decide : 82 ≤ mersenne 7) (mersenne_le_mersenne.mpr hn)

private theorem mersenne_mod82 (n k : ℕ) (hn : n = 82 * k + 23) :
    Nat.ModEq (2 ^ 82 - 1) (mersenne n) (2 ^ 23 - 1) := by
  let m : ℕ := 2 ^ 82 - 1
  have hperiod : Nat.ModEq m (2 ^ 82) 1 := by decide
  have hexp : Nat.ModEq m (2 ^ n) (2 ^ 23) := by
    rw [hn, pow_add, pow_mul]
    simpa only [one_pow, one_mul] using (hperiod.pow k).mul_right (2 ^ 23)
  change Nat.ModEq m (2 ^ n - 1) (2 ^ 23 - 1)
  exact Nat.ModEq.sub_right (pow_pos (by decide : 0 < (2 : ℕ)) _)
    (pow_pos (by decide : 0 < (2 : ℕ)) _) hexp

private theorem candidate_gcd (p : ℕ)
    (hseed : Nat.ModEq (2 ^ 82 - 1) p (2 ^ 23 - 1)) :
    Nat.gcd (q41Candidate p) (2 ^ 82 - 1) = 1 := by
  unfold q41Candidate
  calc
    Nat.gcd (82 * p + 1) (2 ^ 82 - 1) =
        Nat.gcd (82 * (2 ^ 23 - 1) + 1) (2 ^ 82 - 1) :=
      ((hseed.mul_left 82).add_right 1).gcd_eq
    _ = 1 := by decide

private theorem candidate_lt_square {p : ℕ} (h : 82 ≤ p) :
    82 * p + 1 < (p + 1) ^ 2 := by
  nlinarith [Nat.mul_le_mul_right p h]

/-- A form of Pocklington's argument using the order of the single element
`2 ^ 82` in the prime field belonging to a divisor of the candidate. -/
private theorem prime_of_base82 {p : ℕ} (hp : Nat.Prime p) (hsize : 82 ≤ p)
    (hgcd : Nat.gcd (82 * p + 1) (2 ^ 82 - 1) = 1)
    (hpass : Nat.ModEq (82 * p + 1) ((2 ^ p) ^ 82) 1) :
    Nat.Prime (82 * p + 1) := by
  by_contra hn
  let r := Nat.minFac (82 * p + 1)
  have hrprime : Nat.Prime r := Nat.minFac_prime (by omega : 82 * p + 1 ≠ 1)
  have hrc : r ∣ 82 * p + 1 := Nat.minFac_dvd _
  letI : Fact (Nat.Prime r) := ⟨hrprime⟩
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let b : ℕ := 2 ^ 82
  have hpass' : Nat.ModEq (82 * p + 1) (b ^ p) 1 := by
    dsimp only [b]
    simpa only [← pow_mul, Nat.mul_comm p 82] using hpass
  have hpow : (b : ZMod r) ^ p = 1 := by
    have hh := (ZMod.natCast_eq_natCast_iff (b ^ p) 1 r).mpr
      (Nat.ModEq.of_dvd hrc hpass')
    simpa only [Nat.cast_pow, Nat.cast_one] using hh
  have hb_one : (b : ZMod r) ≠ 1 := by
    intro heq
    have heq' : (b : ZMod r) = ((1 : ℕ) : ZMod r) := by
      simpa only [Nat.cast_one] using heq
    have hbdiv : r ∣ b - 1 :=
      ((ZMod.natCast_eq_natCast_iff b 1 r).mp heq').symm.dvd'
    have hdiv1 : r ∣ 1 := by
      rw [← hgcd]
      exact Nat.dvd_gcd hrc hbdiv
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hdiv1
    exact (not_le_of_gt hrprime.one_lt) hle
  have hb_zero : (b : ZMod r) ≠ 0 := by
    intro heq
    rw [heq, zero_pow hp.ne_zero] at hpow
    exact zero_ne_one hpow
  have horder : orderOf (b : ZMod r) = p := orderOf_eq_prime hpow hb_one
  have hpred : p ∣ r - 1 := by
    simpa only [horder] using ZMod.orderOf_dvd_card_sub_one hb_zero
  have hr_two := hrprime.two_le
  have hple := Nat.le_of_dvd (by omega : 0 < r - 1) hpred
  have hlower : (p + 1) ^ 2 ≤ r ^ 2 := by
    have hle : p + 1 ≤ r := by omega
    simpa only [sq] using Nat.mul_le_mul hle hle
  have hupper : r ^ 2 ≤ 82 * p + 1 :=
    Nat.minFac_sq_le_self (by omega : 0 < 82 * p + 1) hn
  exact (not_le_of_gt (candidate_lt_square hsize)) (hlower.trans hupper)


private theorem candidate_prime_from_residue (p R : ℕ)
    (hp : Nat.Prime p) (hsize : 82 ≤ p)
    (hgcd : Nat.gcd (q41Candidate p) (2 ^ 82 - 1) = 1)
    (hR : Nat.ModEq (q41Candidate p) (2 ^ p) R)
    (h82 : Nat.ModEq (q41Candidate p) (R ^ 82) 1) :
    Nat.Prime (q41Candidate p) ∧ p < q41Candidate p := by
  exact ⟨prime_of_base82 hp hsize hgcd ((hR.pow 82).trans h82), candidate_gt p⟩

private theorem seed_ge_82 : 82 ≤ recordSeed :=
  mersenne_ge_82 136279841 (by decide)

private theorem seed_mod82 : Nat.ModEq (2 ^ 82 - 1) recordSeed (2 ^ 23 - 1) :=
  mersenne_mod82 136279841 1661949 (by decide)

/- Prevent elaborator tactics/definitional equality heuristics from unfolding
the fixed seed below. No kernel checks are disabled. -/
attribute [local irreducible] recordSeed

theorem q41_gt_recordSeed : recordSeed < q41 :=
  candidate_gt recordSeed

theorem q41_base_gcd : Nat.gcd q41 (2 ^ 82 - 1) = 1 :=
  candidate_gcd recordSeed seed_mod82

/-- The fixed-candidate primality and growth implication. Neither the seed
primality nor the numerical residue is supplied by this declaration. -/
theorem Q41_RECORD_PRIME_OF_RESIDUE (hp : Nat.Prime recordSeed) {R : ℕ}
    (hR : Nat.ModEq q41 (2 ^ recordSeed) R)
    (h82 : Nat.ModEq q41 (R ^ 82) 1) :
    Nat.Prime q41 ∧ recordSeed < q41 :=
  candidate_prime_from_residue recordSeed R hp seed_ge_82 q41_base_gcd hR h82

end PrimeSeedAdmissibility

#check PrimeSeedAdmissibility.Q41_RECORD_PRIME_OF_RESIDUE
#print axioms PrimeSeedAdmissibility.q41_gt_recordSeed
#print axioms PrimeSeedAdmissibility.q41_base_gcd
#print axioms PrimeSeedAdmissibility.Q41_RECORD_PRIME_OF_RESIDUE
