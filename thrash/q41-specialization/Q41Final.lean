import Q41ResidueIdentity

/-!
# Final Q41 prime receiving endpoints

The structural certificate and symbolic square-trace identity are already
separate modules.  This file composes them into the exact fixed-candidate
`Nat.Prime` conclusion.  It introduces no numerical residue and performs no
large computation: an exact residue or square-trace witness remains an
explicit hypothesis.

The fixed-seed conclusion uses the project's displayed input
`RECORD_SEED_IS_PRIME` from `PrimeSeedAdmissibility`.
-/

namespace PrimeSeedAdmissibility

private theorem candidate_pos (p : ℕ) :
    0 < q41Candidate p := by
  unfold q41Candidate
  omega

/-- Generic conversion from a canonical remainder equality to `Nat.ModEq`.
Keeping this proof symbolic avoids fixed-seed kernel normalization. -/
private theorem modEq_of_exact_mod {m a R : ℕ}
    (hm : 0 < m) (hR : a % m = R) :
    Nat.ModEq m a R := by
  have hRlt : R < m := by
    rw [← hR]
    exact Nat.mod_lt a hm
  change a % m = R % m
  rw [hR, Nat.mod_eq_of_lt hRlt]

/-- An exact canonical residue satisfying the order test closes primality of
`Q41 = 82 * recordSeed + 1`. -/
theorem Q41_PRIME_OF_EXACT_RESIDUE {R : ℕ}
    (hR : 2 ^ recordSeed % q41Candidate recordSeed = R)
    (h82 : Nat.ModEq (q41Candidate recordSeed) (R ^ 82) 1) :
    Nat.Prime (q41Candidate recordSeed) := by
  have hRmod : Nat.ModEq (q41Candidate recordSeed) (2 ^ recordSeed) R :=
    modEq_of_exact_mod (candidate_pos recordSeed) hR
  exact
    (Q41_RECORD_PRIME_OF_RESIDUE RECORD_SEED_IS_PRIME hRmod h82).1

/-- A terminal modular square trace and the final order check close the exact
fixed-candidate primality statement. -/
theorem Q41_PRIME_OF_SQUARE_TRACE {u : ℕ}
    (hu : u < q41Candidate recordSeed)
    (htrace : Nat.ModEq (q41Candidate recordSeed)
      (q41SquareSteps (q41Candidate recordSeed) (2 ^ (2 ^ 27)) 136279814) u)
    (h82 : Nat.ModEq (q41Candidate recordSeed)
      ((q41HalfResidue (q41Candidate recordSeed) u) ^ 82) 1) :
    Nat.Prime (q41Candidate recordSeed) := by
  exact Q41_PRIME_OF_EXACT_RESIDUE
    (Q41_RESIDUE_OF_SQUARE_TRACE hu htrace) h82

/-- Equality to an externally computed terminal square value is sufficient;
this is the direct receiver for a verified numerical trace certificate. -/
theorem Q41_PRIME_OF_EXACT_SQUARE_VALUE {u : ℕ}
    (hu : u < q41Candidate recordSeed)
    (htrace :
      q41SquareSteps (q41Candidate recordSeed) (2 ^ (2 ^ 27)) 136279814 = u)
    (h82 : Nat.ModEq (q41Candidate recordSeed)
      ((q41HalfResidue (q41Candidate recordSeed) u) ^ 82) 1) :
    Nat.Prime (q41Candidate recordSeed) := by
  apply Q41_PRIME_OF_SQUARE_TRACE hu
  · rw [htrace]
  · exact h82

end PrimeSeedAdmissibility

#check PrimeSeedAdmissibility.Q41_PRIME_OF_EXACT_RESIDUE
#check PrimeSeedAdmissibility.Q41_PRIME_OF_SQUARE_TRACE
#check PrimeSeedAdmissibility.Q41_PRIME_OF_EXACT_SQUARE_VALUE
#print axioms PrimeSeedAdmissibility.Q41_PRIME_OF_EXACT_RESIDUE
#print axioms PrimeSeedAdmissibility.Q41_PRIME_OF_SQUARE_TRACE
#print axioms PrimeSeedAdmissibility.Q41_PRIME_OF_EXACT_SQUARE_VALUE
