import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.Core
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.NormCast
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
noncomputable section

namespace AttackOnZetaSeriousCandidateKGRH

open Filter

/-- The adjacent-degree KINGS polynomial. -/
def kingsPolynomial (k n : ℕ) : ℕ :=
  n ^ (3 * k - 1) * (n - 1)

/-- The actual odd-zeta KINGS phase at the prime index n. -/
def kingsPhase (k n : ℕ) : ℂ :=
  Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I *
      (oddZeta k : ℂ) * (kingsPolynomial k n : ℂ))

/-- The Euler coefficient: the KINGS phase on primes in the class 1 mod L. -/
def kingsEulerCoeff (k L n : ℕ) : ℂ :=
  if n.Prime ∧ (n : ZMod L) = 1 then kingsPhase k n else 0

/-- The prime von-Mangoldt weight in the residue class 1 modulo L.
The conjunction is the canonical support representation used by the
L-series summability proof. -/
def progressionPrimeWeight (L n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ZMod L) = 1 then
    ArithmeticFunction.vonMangoldt n
  else 0


/-- The progression prime weights are nonnegative. -/
theorem progressionPrimeWeight_nonneg (L n : ℕ) :
    0 ≤ progressionPrimeWeight L n := by
  by_cases h : n.Prime ∧ (n : ZMod L) = 1
  · simp only [progressionPrimeWeight, if_pos h]
    exact ArithmeticFunction.vonMangoldt_nonneg
  · simp [progressionPrimeWeight, h]

/-- Real prime Dirichlet term. The progression weight vanishes at zero. -/
def primeTerm (L n : ℕ) (sigma : ℝ) : ℝ :=
  progressionPrimeWeight L n / (n : ℝ) ^ sigma

/-- The untwisted positive prime Dirichlet series on the progression. -/
def primeSeries (L : ℕ) (sigma : ℝ) : ℝ :=
  ∑' n : ℕ, primeTerm L n sigma

/-- The logarithmic coefficient of the KINGS Euler series. -/
def kingsPrimeCoeff (k L n : ℕ) : ℂ :=
  LSeries.logMul (kingsEulerCoeff k L) n

/-- The KINGS logarithmic-derivative series, as a genuine Mathlib L-series. -/
def kingsPrimeSeries (k L : ℕ) (s : ℂ) : ℂ :=
  LSeries (kingsPrimeCoeff k L) s

/--
A strong KGRH slice is an analytic, zero-free continuation of the actual
KINGS prime product. The Euler-product identity fixes the object being
continued.
-/
structure StrongKGRHSlice (k L : ℕ) where
  modulus_ge_two : 2 ≤ L
  K : ℂ → ℂ
  analytic : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → AnalyticAt ℂ K s
  zeroFree : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → K s ≠ 0
  eulerProduct : ∀ s : ℂ, 1 < s.re →
    K s = Complex.exp
      ((L.totient : ℂ) * LSeries (kingsEulerCoeff k L) s)

/-- The logarithmic derivative of the continued KINGS product. -/
def logDerivative {k L : ℕ} (H : StrongKGRHSlice k L) (s : ℂ) : ℂ :=
  -(deriv H.K s) / H.K s

/-- CX03: strong KGRH on an unbounded cofinal factorial family. -/
def KGRHStrongCofinal : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ J : ℕ, 2 ≤ J →
    ∃ j : ℕ, J ≤ j ∧ Nonempty (StrongKGRHSlice k j.factorial)


/-- The weakest strong-KGRH cofinal input needed for zeta(7), namely k=3. -/
def KGRHStrongCofinalSeven : Prop :=
  ∀ J : ℕ, 2 ≤ J →
    ∃ j : ℕ, J ≤ j ∧ Nonempty (StrongKGRHSlice 3 j.factorial)

/-- The global KGRH cofinal admission supplies the k=3 slice. -/
theorem KGRHStrongCofinal.toSeven
    (h : KGRHStrongCofinal) : KGRHStrongCofinalSeven := by
  intro J hJ
  exact h 3 (by norm_num) J hJ

/-- Every KINGS phase has unit modulus. -/
theorem kingsPhase_norm (k n : ℕ) : ‖kingsPhase k n‖ = 1 := by
  unfold kingsPhase
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

/-- The Euler coefficients are bounded by one, hence have abscissa at most one. -/
theorem kingsEulerCoeff_abscissa_le_one (k L : ℕ) :
    LSeries.abscissaOfAbsConv (kingsEulerCoeff k L) ≤ 1 := by
  apply LSeries.abscissaOfAbsConv_le_of_le_const
  refine ⟨1, ?_⟩
  intro n hn
  by_cases h : n.Prime ∧ (n : ZMod L) = 1
  · simp [kingsEulerCoeff, h, kingsPhase_norm]
  · simp [kingsEulerCoeff, h]

/-- The real prime progression Dirichlet series converges for sigma>1. -/
theorem primeSeries_summable
    (L : ℕ) (hL : 2 ≤ L) (sigma : ℝ) (hsigma : 1 < sigma) :
    Summable (fun n : ℕ => primeTerm L n sigma) := by
  letI : NeZero L := ⟨by omega⟩
  have habsc :
      LSeries.abscissaOfAbsConv
        (fun n : ℕ => (progressionPrimeWeight L n : ℂ)) ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable ?_
    intro y hy
    have hbase :
        LSeriesSummable
          (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
          (y : ℂ) :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (y : ℂ))
        (show 1 < (y : ℂ).re by simpa using hy)
    unfold LSeriesSummable at hbase ⊢
    have hprime := hbase.indicator
      {n : ℕ | n.Prime ∧ (n : ZMod L) = 1}
    convert! hprime
    ext1 n
    by_cases hn : n.Prime ∧ (n : ZMod L) = 1
    · simp [LSeries.term_def, progressionPrimeWeight, hn, hn.1.ne_zero]
    · simp [LSeries.term_def, progressionPrimeWeight, hn]
  have habsc' :
      LSeries.abscissaOfAbsConv
        (fun n : ℕ => (progressionPrimeWeight L n : ℂ)) < sigma :=
    habsc.trans_lt (by exact_mod_cast hsigma)
  simpa [primeTerm, progressionPrimeWeight] using
    (LSeries.summable_real_of_abscissaOfAbsConv_lt habsc')

/-- The exponent-one prime progression series is not summable.

This is the existing Mathlib theorem on the von-Mangoldt function in an
invertible residue class, specialized to the unit class 1 modulo L.
-/
theorem progressionPrimeWeight_eq_prime_residueClass
    (L n : ℕ) :
    progressionPrimeWeight L n =
      if n.Prime then
        ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod L) n
      else 0 := by
  by_cases hp : n.Prime <;> by_cases hc : (n : ZMod L) = 1
  · simp [progressionPrimeWeight, ArithmeticFunction.vonMangoldt.residueClass, hp, hc]
  · simp [progressionPrimeWeight, ArithmeticFunction.vonMangoldt.residueClass, hp, hc]
  · simp [progressionPrimeWeight, hp, hc]
  · simp [progressionPrimeWeight, hp, hc]

/-- The prime progression weight has the nonsummability supplied by
Mathlib's prime-restricted von-Mangoldt theorem. -/
theorem progressionPrimeWeights_notSummable (L : ℕ) (hL : 2 ≤ L) :
    ¬ Summable (fun n : ℕ =>
      progressionPrimeWeight L n / (n : ℝ)) := by
  letI : NeZero L := ⟨by omega⟩
  have hnot :=
    ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div
      (a := (1 : ZMod L)) isUnit_one
  have heq :
      (fun n : ℕ => progressionPrimeWeight L n / (n : ℝ)) =
        (fun n : ℕ =>
          (if n.Prime then
            ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod L) n
          else 0) / (n : ℝ)) := by
    funext n
    rw [progressionPrimeWeight_eq_prime_residueClass]
  simpa only [heq] using hnot

/-- The exponent-one finite partial sums in the progression diverge. -/
theorem progressionPrimePartialSums_tendsto_atTop
    (L : ℕ) (hL : 2 ≤ L) :
    Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N,
        progressionPrimeWeight L n / (n : ℝ))
      atTop atTop := by
  exact
    (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => div_nonneg (progressionPrimeWeight_nonneg L n)
        (Nat.cast_nonneg n))).mp
      (progressionPrimeWeights_notSummable L hL)

end AttackOnZetaSeriousCandidateKGRH
