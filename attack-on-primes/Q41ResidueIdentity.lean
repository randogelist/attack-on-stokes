import Q41Certificate

namespace PrimeSeedAdmissibility

/-- Starting with the supplied residue, perform exactly n modular squarings. -/
def q41SquareSteps (m x : ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 => q41SquareSteps m x n ^ 2 % m

private theorem squareSteps_congr (m x n : ℕ) :
    Nat.ModEq m (q41SquareSteps m x n) (x ^ (2 ^ n)) := by
  induction n with
  | zero =>
    simpa only [q41SquareSteps, pow_zero, pow_one] using (Nat.ModEq.refl (n := m) x)
  | succ n ih =>
    calc
      q41SquareSteps m x (n + 1) ≡ q41SquareSteps m x n ^ 2 [MOD m] :=
        Nat.mod_modEq _ _
      _ ≡ (x ^ (2 ^ n)) ^ 2 [MOD m] := ih.pow 2
      _ = x ^ (2 ^ (n + 1)) := by rw [pow_succ (2 : ℕ) n, pow_mul]

private theorem squares_from (m p e start n : ℕ)
    (he : p + 1 = 2 ^ e) (hn : start + n = e) :
    Nat.ModEq m (q41SquareSteps m (2 ^ (2 ^ start)) n) (2 * 2 ^ p) := by
  calc
    q41SquareSteps m (2 ^ (2 ^ start)) n
        ≡ (2 ^ (2 ^ start)) ^ (2 ^ n) [MOD m] := squareSteps_congr _ _ _
    _ = 2 ^ (2 ^ (start + n)) := by rw [← pow_mul, ← pow_add]
    _ = 2 ^ (2 ^ e) := congrArg (fun t : ℕ => (2 : ℕ) ^ (2 ^ t)) hn
    _ = 2 ^ (p + 1) := congrArg (fun t : ℕ => (2 : ℕ) ^ t) he.symm
    _ = 2 * 2 ^ p := by rw [pow_succ, Nat.mul_comm]

/-- Canonical division of a residue by two modulo an odd positive integer. -/
def q41HalfResidue (m u : ℕ) : ℕ :=
  if u % 2 = 0 then u / 2 else (u + m) / 2

private theorem doubled_half (m u : ℕ) (hm : m % 2 = 1) :
    Nat.ModEq m u (2 * q41HalfResidue m u) := by
  unfold q41HalfResidue
  split
  next h =>
    have he : 2 * (u / 2) = u := by omega
    simpa only [he] using (Nat.ModEq.refl (n := m) u)
  next h =>
    have he : 2 * ((u + m) / 2) = u + m := by omega
    simpa only [he] using (show Nat.ModEq m u (u + m) from Nat.add_modEq_right.symm)

private theorem half_lt {m u : ℕ} (hu : u < m) : q41HalfResidue m u < m := by
  unfold q41HalfResidue
  split <;> omega

private theorem candidate_odd (p : ℕ) : q41Candidate p % 2 = 1 := by
  unfold q41Candidate
  omega

private theorem candidate_residue (p u : ℕ) (hu : u < q41Candidate p)
    (htrace : Nat.ModEq (q41Candidate p) (2 * 2 ^ p) u) :
    2 ^ p % q41Candidate p = q41HalfResidue (q41Candidate p) u := by
  have hodd : q41Candidate p % 2 = 1 := candidate_odd p
  have hmod : Nat.ModEq 2 (q41Candidate p) 1 := hodd
  have hgcd : Nat.gcd (q41Candidate p) 2 = 1 := hmod.gcd_eq.trans (by decide)
  have hR : Nat.ModEq (q41Candidate p) (2 ^ p) (q41HalfResidue (q41Candidate p) u) :=
    Nat.ModEq.cancel_left_of_coprime hgcd
      (htrace.trans (doubled_half (q41Candidate p) u hodd))
  change 2 ^ p % q41Candidate p = q41HalfResidue (q41Candidate p) u % q41Candidate p at hR
  rwa [Nat.mod_eq_of_lt (half_lt hu)] at hR

private theorem candidate_composite (p R : ℕ)
    (hR : Nat.ModEq (q41Candidate p) (2 ^ p) R)
    (hfail : ¬ Nat.ModEq (q41Candidate p) (R ^ 82) 1) :
    ¬ Nat.Prime (q41Candidate p) := by
  intro hc
  have hmod : Nat.ModEq 2 (q41Candidate p) 1 := candidate_odd p
  have hcop : Nat.Coprime (q41Candidate p) 2 := hmod.gcd_eq.trans (by decide)
  have he : p * 82 = q41Candidate p - 1 := by
    unfold q41Candidate
    omega
  have hpass : Nat.ModEq (q41Candidate p) ((2 ^ p) ^ 82) 1 := by
    rw [← pow_mul, he]
    exact Nat.ModEq.pow_card_sub_one_eq_one hc hcop.symm
  exact hfail ((hR.pow 82).symm.trans hpass)

private theorem seed_succ_pow : recordSeed + 1 = 2 ^ 136279841 :=
  succ_mersenne 136279841

attribute [local irreducible] recordSeed

/-- Symbolic identity; no numerical modular squarings are evaluated. -/
theorem Q41_SQUARES_FROM_27 :
    Nat.ModEq q41 (q41SquareSteps q41 (2 ^ (2 ^ 27)) 136279814)
      (2 * 2 ^ recordSeed) :=
  squares_from q41 recordSeed 136279841 27 136279814 seed_succ_pow (by decide)

/-- A verified terminal trace determines the exact residue. -/
theorem Q41_RESIDUE_OF_SQUARE_TRACE {u : ℕ} (hu : u < q41)
    (htrace : Nat.ModEq q41 (q41SquareSteps q41 (2 ^ (2 ^ 27)) 136279814) u) :
    2 ^ recordSeed % q41 = q41HalfResidue q41 u :=
  candidate_residue recordSeed u hu (Q41_SQUARES_FROM_27.symm.trans htrace)

/-- Failure of the residue test is a compositeness certificate with no
assumption on primality of the seed. -/
theorem Q41_COMPOSITE_OF_RESIDUE {R : ℕ}
    (hR : Nat.ModEq q41 (2 ^ recordSeed) R)
    (hfail : ¬ Nat.ModEq q41 (R ^ 82) 1) : ¬ Nat.Prime q41 :=
  candidate_composite recordSeed R hR hfail

end PrimeSeedAdmissibility

#print axioms PrimeSeedAdmissibility.Q41_SQUARES_FROM_27
#print axioms PrimeSeedAdmissibility.Q41_RESIDUE_OF_SQUARE_TRACE
#print axioms PrimeSeedAdmissibility.Q41_COMPOSITE_OF_RESIDUE
