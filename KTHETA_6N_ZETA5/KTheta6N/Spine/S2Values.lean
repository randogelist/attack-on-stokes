import KTheta6N.Spine.SmallResidues
import KTheta6N.Spine.SmallNewton

/-!
Candidate reduction of actual normalized-pullback integrality to two
specific binomial identities. The identities are explicit hypotheses and
are NOT proved here. No local Lean execution has been performed.
-/

open Polynomial

namespace KTheta.SmallStep2.Values
noncomputable section

/-- The factorial-normalized evaluation of the actual denominator. -/
def normalizedD (n a : ℕ) : ℚ :=
  (Family.D n).eval (-(a : ℚ)^2) / (n.factorial : ℚ)^2

/-- Exact binomial identity still required for the frozen denominator. -/
def DenominatorBinomial (n a : ℕ) : Prop :=
  normalizedD n a =
    (Apery.bin n).eval (((n : ℤ) + (a : ℤ) : ℤ) : ℚ) *
    (Apery.bin n).eval (((n : ℤ) - (a : ℤ) : ℤ) : ℚ)

/-- Exact binomial identity still required for a nonzero frozen row. -/
def RowBinomial (i a : ℕ) : Prop :=
  (Phase3Small.q i).eval (-(a : ℚ)^2) =
    (Apery.bin (2*i)).eval (((i : ℤ) + (a : ℤ) : ℤ) : ℚ) +
    (Apery.bin (2*i)).eval (((i : ℤ) + (a : ℤ) - 1 : ℤ) : ℚ)

/-- The true normalized pullback factors into the normalized denominator
and the two actual frozen basis-row evaluations. -/
theorem normalizedPullback_factor (n : ℕ) (i j : Fin (6*n)) (a : ℕ) :
    SmallFocus.Residues.normalizedPullback n i j a =
      (-1 : ℚ)^(8*n) * (a : ℚ)^5 * (normalizedD n a)^5 *
        (Phase3Small.q i.val).eval (-(a : ℚ)^2) *
        (Phase3Small.q j.val).eval (-(a : ℚ)^2) := by
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h8 : ((8*n).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (8*n)
  simp only [SmallFocus.Residues.normalizedPullback, Apery.pull,
    Phase5Small.entryNumerator, Phase3Small.entryScale, Phase3Small.q,
    normalizedD, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_neg]
  field_simp [hn, h8] <;> ring

/-- The denominator identity supplies its p-integrality for every prime. -/
theorem normalizedD_integral_of_binomial (n p a : ℕ) [Fact p.Prime]
    (h : DenominatorBinomial n a) : Apery.VG p (normalizedD n a) 0 := by
  rw [h]
  have h1 := SmallFocus.Newton.bin_eval_int p n ((n : ℤ) + (a : ℤ))
  have h2 := SmallFocus.Newton.bin_eval_int p n ((n : ℤ) - (a : ℤ))
  simpa only [zero_add] using h1.mul h2

/-- The nonzero-row binomial identity supplies p-integrality of the actual
row value; the zero row is handled separately without an identity. -/
theorem row_integral_of_binomial (p i a : ℕ) [Fact p.Prime]
    (h : i ≠ 0 → RowBinomial i a) :
    Apery.VG p ((Phase3Small.q i).eval (-(a : ℚ)^2)) 0 := by
  by_cases hi : i = 0
  · subst i
    simpa [Phase3Small.q, Phase3Small.rowCoefficient, Phase3Small.monicRow]
      using (Apery.VG.one (p := p))
  · rw [h hi]
    exact (SmallFocus.Newton.bin_eval_int p (2*i) ((i : ℤ) + (a : ℤ))).add
      (SmallFocus.Newton.bin_eval_int p (2*i) ((i : ℤ) + (a : ℤ) - 1))

/-- The required actual pullback value is p-integral once the explicitly
stated denominator and two row identities have been established. -/
theorem normalizedPullback_integral_of_binomials
    (n p : ℕ) [Fact p.Prime] (i j : Fin (6*n)) (a : ℕ)
    (hD : DenominatorBinomial n a)
    (hi : i.val ≠ 0 → RowBinomial i.val a)
    (hj : j.val ≠ 0 → RowBinomial j.val a) :
    Apery.VG p (SmallFocus.Residues.normalizedPullback n i j a) 0 := by
  rw [normalizedPullback_factor n i j a]
  have hs : Apery.VG p ((-1 : ℚ)^(8*n)) 0 := by
    simpa using (Apery.VG.intCast (p := p) (-1)).pow (8*n)
  have ha : Apery.VG p ((a : ℚ)^5) 0 := by
    simpa using (Apery.VG.natCast (p := p) a).pow 5
  have hden : Apery.VG p ((normalizedD n a)^5) 0 := by
    simpa using (normalizedD_integral_of_binomial n p a hD).pow 5
  have hrowi := row_integral_of_binomial p i.val a hi
  have hrowj := row_integral_of_binomial p j.val a hj
  simpa only [zero_add] using (((hs.mul ha).mul hden).mul hrowi).mul hrowj

end
end KTheta.SmallStep2.Values
