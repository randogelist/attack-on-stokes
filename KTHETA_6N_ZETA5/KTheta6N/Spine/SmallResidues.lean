import KTheta6N.Spine.P7Small

/-!
Small-prime residue reduction for the actual frozen pullback numerator.
This is a Lean candidate, not a proof of the remaining arithmetic inputs.
The factorial/binomial residue identity and integer-valuedness of the
normalized pullback remain explicit hypotheses. The reciprocal central
binomial bound is derived using Mathlib's factorization estimate.
-/

namespace KTheta.SmallFocus.Residues

noncomputable section

/-- The pullback numerator after extracting the square factorial scale. -/
def normalizedPullback (n : ℕ) (i j : Fin (6*n)) (a : ℕ) : ℚ :=
  (Apery.pull (8*n) (Phase5Small.entryNumerator n i j)).eval (a : ℚ) /
    ((Nat.factorial (8*n) : ℚ)^2)

/-- The proposed explicit residue identity, stated separately from its
not-yet-proved factorial-product proof. -/
def BinomialResidueIdentity (n : ℕ) (i j : Fin (6*n)) : Prop :=
  ∀ a : ℕ, n < a → a ≤ 8*n →
    Apery.resP (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
      (Apery.PlK (8*n)) (a : ℤ) =
        ((-1 : ℤ)^(8*n-a) : ℚ) * (a : ℚ) * normalizedPullback n i j a *
          (((16*n).choose (8*n+a) : ℕ) : ℚ) *
          ((((16*n).choose (8*n) : ℕ) : ℚ)⁻¹)

/-- The reciprocal central-binomial valuation follows from Mathlib's
general logarithmic upper bound on prime factors of binomial coefficients.
This includes small primes, provided the compiler accepts the library API. -/
theorem central_binomial_reciprocal (n p : ℕ) [Fact p.Prime] :
    Apery.VG p ((((16*n).choose (8*n) : ℕ) : ℚ)⁻¹)
      (-(Nat.log p (34*n+2) : ℚ)) := by
  have hp : p.Prime := Fact.out
  have hv : padicValNat p ((16*n).choose (8*n)) ≤ Nat.log p (16*n) := by
    rw [← Nat.factorization_def _ hp]
    exact Nat.factorization_choose_le_log
  have hv' : padicValNat p ((16*n).choose (8*n)) ≤ Nat.log p (34*n+2) :=
    hv.trans (Nat.log_mono_right (by omega))
  have hne : (((16*n).choose (8*n) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_ne_zero (show 8*n ≤ 16*n by omega))
  apply Apery.VG.inv hne
  rw [padicValRat.of_nat]
  exact_mod_cast hv'

/-- The valuation part of the paper's residue argument, conditional on
the exact residue identity and the two remaining number-theoretic bounds. -/
theorem positive_retained_of_binomial_data (n p : ℕ) [Fact p.Prime]
    (i j : Fin (6*n))
    (hid : BinomialResidueIdentity n i j)
    (hW : ∀ a : ℕ, n < a → a ≤ 8*n →
      Apery.VG p (normalizedPullback n i j a) 0)
    (hcentral : Apery.VG p ((((16*n).choose (8*n) : ℕ) : ℚ)⁻¹)
      (-(Nat.log p (34*n+2) : ℚ))) :
    ∀ a : ℕ, n < a → a ≤ 8*n →
      Apery.VG p (Apery.resP
        (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
        (Apery.PlK (8*n)) (a : ℤ))
        (-(Nat.log p (34*n+2) : ℚ)) := by
  intro a han ha8
  rw [hid a han ha8]
  have hsign : Apery.VG p (((-1 : ℤ)^(8*n-a) : ℤ) : ℚ) 0 :=
    Apery.VG.intCast _
  have ha : Apery.VG p (a : ℚ) 0 := Apery.VG.natCast _
  have hnum : Apery.VG p (((16*n).choose (8*n+a) : ℕ) : ℚ) 0 :=
    Apery.VG.natCast _
  have h := (((hsign.mul ha).mul (hW a han ha8)).mul hnum).mul hcentral
  simpa only [zero_add, Int.cast_pow] using h

/-- Symmetry and the known zero residues extend the conditional positive
estimate to every signed pullback pole. -/
theorem all_signed_of_binomial_data (n p : ℕ) [Fact p.Prime]
    (i j : Fin (6*n))
    (hid : BinomialResidueIdentity n i j)
    (hW : ∀ a : ℕ, n < a → a ≤ 8*n →
      Apery.VG p (normalizedPullback n i j a) 0)
    (hcentral : Apery.VG p ((((16*n).choose (8*n) : ℕ) : ℚ)⁻¹)
      (-(Nat.log p (34*n+2) : ℚ))) :
    ∀ r ∈ Apery.PlK (8*n), Apery.VG p
      (Apery.resP (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
        (Apery.PlK (8*n)) r) (-(Nat.log p (34*n+2) : ℚ)) :=
  Phase7Small.all_residues_of_positive_retained n p i j
    (positive_retained_of_binomial_data n p i j hid hW hcentral)

/-- All signed residue bounds follow from the actual identity and
integrality of normalized pullback values. No binomial valuation premise
remains in this candidate theorem. -/
theorem all_signed_of_binomial_identity_and_values (n p : ℕ) [Fact p.Prime]
    (i j : Fin (6*n))
    (hid : BinomialResidueIdentity n i j)
    (hW : ∀ a : ℕ, n < a → a ≤ 8*n →
      Apery.VG p (normalizedPullback n i j a) 0) :
    ∀ r ∈ Apery.PlK (8*n), Apery.VG p
      (Apery.resP (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
        (Apery.PlK (8*n)) r) (-(Nat.log p (34*n+2) : ℚ)) :=
  all_signed_of_binomial_data n p i j hid hW (central_binomial_reciprocal n p)

end
end KTheta.SmallFocus.Residues
