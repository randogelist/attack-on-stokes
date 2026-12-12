import KTheta6N.Spine.P5Small

/-!
Candidate small-prime factorial budget. The concrete entry prefactor has a
positive integral factorial contribution. This file does not establish the
row-factor, residue, or polynomial-part estimates, and the small-prime
coefficient premise remains open. No Lean compiler has checked this file.
-/

namespace KTheta.SmallFocus.Bridge

noncomputable section

/-- Iterated binomial divisibility: k copies of n! divide (kn)!. -/
theorem factorial_pow_dvd_factorial_mul (n k : ℕ) :
    n.factorial ^ k ∣ (k*n).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      n.factorial ^ (k+1) = n.factorial ^ k * n.factorial := by rw [pow_succ]
      _ ∣ (k*n).factorial * n.factorial := Nat.mul_dvd_mul ih (dvd_refl _)
      _ ∣ (k*n+n).factorial := Nat.factorial_mul_factorial_dvd_factorial_add _ _
      _ = ((k+1)*n).factorial := by rw [Nat.succ_mul]

/-- The factorial quotient in each concrete matrix entry has the exact
form (n!)^6 times a natural square. -/
theorem entryScale_factorization (n : ℕ) :
    ∃ t : ℕ, Phase3Small.entryScale n = (n.factorial : ℚ)^6 * (t : ℚ)^2 := by
  obtain ⟨t, ht⟩ := factorial_pow_dvd_factorial_mul n 8
  refine ⟨t, ?_⟩
  have hfac : ((8*n).factorial : ℚ) = (n.factorial : ℚ)^8 * (t : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using congrArg (fun x : ℕ => (x : ℚ)) ht
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  unfold Phase3Small.entryScale
  rw [hfac]
  field_simp [hn] <;> ring

/-- The entry prefactor supplies at least six copies of the p-adic
factorial valuation, at every prime. -/
theorem entryScale_factorial_depth (n p : ℕ) [Fact p.Prime] :
    Apery.VG p (Phase3Small.entryScale n)
      (6 * (padicValNat p n.factorial : ℚ)) := by
  obtain ⟨t, ht⟩ := entryScale_factorization n
  rw [ht]
  have hf : Apery.VG p (n.factorial : ℚ) (padicValNat p n.factorial : ℚ) := by
    right
    simp only [padicValRat.of_nat, Int.cast_natCast, le_refl]
  have hs : Apery.VG p ((t : ℚ)^2) 0 := by
    simpa using (Apery.VG.natCast (p := p) t).pow 2
  simpa using (hf.pow 6).mul hs

/-- A concrete row coefficient loses at most the p-adic valuation of its
factorial denominator. The numerator, including its sign and factor two,
is an integer. -/
theorem rowCoefficient_factorial_depth (i p : ℕ) [Fact p.Prime] :
    Apery.VG p (Phase3Small.rowCoefficient i)
      (-(padicValNat p ((2*i).factorial) : ℚ)) := by
  by_cases hi : i = 0
  · subst i
    simpa [Phase3Small.rowCoefficient] using (Apery.VG.one (p := p))
  · have hs : Apery.VG p ((-1 : ℚ)^i) 0 := by
      simpa using (Apery.VG.intCast (p := p) (-1)).pow i
    have htwo : Apery.VG p (2 : ℚ) 0 := by
      simpa using Apery.VG.natCast (p := p) 2
    have hne : (((2*i).factorial : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (2*i)
    have hinv : Apery.VG p ((((2*i).factorial : ℕ) : ℚ)⁻¹)
        (-(padicValNat p ((2*i).factorial) : ℚ)) := by
      apply Apery.VG.inv hne
      simp only [padicValRat.of_nat, Int.cast_natCast, le_refl]
    simpa [Phase3Small.rowCoefficient, hi, div_eq_mul_inv] using
      (hs.mul htwo).mul hinv

/-- Explicit p-adic budget for the scalar in the actual entry numerator.
The factorial terms have not been compared to the residue or value losses. -/
theorem entry_scalar_factorial_depth (n p i j : ℕ) [Fact p.Prime] :
    Apery.VG p (Phase3Small.entryScale n * Phase3Small.rowCoefficient i *
      Phase3Small.rowCoefficient j)
      (6 * (padicValNat p n.factorial : ℚ) -
        (padicValNat p ((2*i).factorial) : ℚ) -
        (padicValNat p ((2*j).factorial) : ℚ)) := by
  convert ((entryScale_factorial_depth n p).mul
    (rowCoefficient_factorial_depth i p)).mul
      (rowCoefficient_factorial_depth j p) using 1 <;> ring

end
end KTheta.SmallFocus.Bridge
