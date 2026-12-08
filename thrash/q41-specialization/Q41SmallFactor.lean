import Q41Certificate

/-!
# Small-factor fallback for Q41

This module does not search for a factor.  It provides the proof-side bridge
needed if an external bounded sieve reports one: a verified modular identity
for a nontrivial proper divisor yields a kernel-checked compositeness theorem
without executing the full Q41 residue chain.
-/

namespace PrimeSeedAdmissibility

/-- A nontrivial proper divisor refutes primality of the fixed Q41 candidate. -/
theorem Q41_COMPOSITE_OF_FACTOR {d : ℕ}
    (hd_one : 1 < d)
    (hd_lt : d < q41Candidate recordSeed)
    (hdvd : d ∣ q41Candidate recordSeed) :
    ¬ Nat.Prime (q41Candidate recordSeed) :=
  Nat.not_prime_of_dvd_of_ne hdvd (ne_of_gt hd_one) (ne_of_lt hd_lt)

/-- One-step exposure of the imported symbolic seed. -/
private theorem recordSeed_eq_mersenne :
    recordSeed = mersenne 136279841 := rfl

attribute [local irreducible] recordSeed

private theorem recordSeed_succ_eq_pow :
    recordSeed + 1 = 2 ^ 136279841 := by
  rw [recordSeed_eq_mersenne]
  exact succ_mersenne 136279841

/-- Generic arithmetic bridge.  Keeping the seed and its power symbolic here
prevents the kernel from normalizing a fixed 136-million-bit expression. -/
private theorem candidate_factor_of_power
    {p power d r : ℕ}
    (hseed : p + 1 = power)
    (hpow : Nat.ModEq d power r)
    (hlin : Nat.ModEq d (82 * r) 81) :
    d ∣ q41Candidate p := by
  have hshape : q41Candidate p + 81 = 82 * power := by
    unfold q41Candidate
    omega
  have hsum : Nat.ModEq d (q41Candidate p + 81) (0 + 81) := by
    rw [hshape]
    simpa only [zero_add] using (hpow.mul_left 82).trans hlin
  have hz : Nat.ModEq d (q41Candidate p) 0 :=
    Nat.ModEq.add_right_cancel' 81 hsum
  exact Nat.modEq_zero_iff_dvd.mp hz

/-- Convert a small modular-factor calculation into exact divisibility of Q41.
The hypotheses contain only arithmetic modulo `d`; no giant Q41 numeral is
evaluated by this theorem. -/
theorem Q41_FACTOR_OF_MODEQ {d r : ℕ}
    (hpow : Nat.ModEq d (2 ^ 136279841) r)
    (hlin : Nat.ModEq d (82 * r) 81) :
    d ∣ q41Candidate recordSeed :=
  candidate_factor_of_power recordSeed_succ_eq_pow hpow hlin

/-- Direct compositeness endpoint for a factor returned by a bounded sieve. -/
theorem Q41_COMPOSITE_OF_MOD_FACTOR {d r : ℕ}
    (hd_one : 1 < d)
    (hd_lt : d < q41Candidate recordSeed)
    (hpow : Nat.ModEq d (2 ^ 136279841) r)
    (hlin : Nat.ModEq d (82 * r) 81) :
    ¬ Nat.Prime (q41Candidate recordSeed) :=
  Q41_COMPOSITE_OF_FACTOR hd_one hd_lt (Q41_FACTOR_OF_MODEQ hpow hlin)

end PrimeSeedAdmissibility

#check PrimeSeedAdmissibility.Q41_COMPOSITE_OF_FACTOR
#check PrimeSeedAdmissibility.Q41_FACTOR_OF_MODEQ
#check PrimeSeedAdmissibility.Q41_COMPOSITE_OF_MOD_FACTOR
#print axioms PrimeSeedAdmissibility.Q41_COMPOSITE_OF_FACTOR
#print axioms PrimeSeedAdmissibility.Q41_FACTOR_OF_MODEQ
#print axioms PrimeSeedAdmissibility.Q41_COMPOSITE_OF_MOD_FACTOR
