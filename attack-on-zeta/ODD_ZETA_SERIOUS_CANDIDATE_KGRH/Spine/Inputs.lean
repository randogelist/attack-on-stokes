import Mathlib
import Mathlib.NumberTheory.LSeries.PrimesInAP
import OddZetaConditional

set_option autoImplicit false
noncomputable section

namespace AttackOnZetaSeriousCandidateKGRH

open AttackOnZeta

/-- The adjacent-degree KINGS polynomial. -/
def kingsPolynomial (k n : ℕ) : ℕ :=
  n ^ (3 * k - 1) * (n - 1)

/-- The actual odd-zeta KINGS phase at the prime index n. -/
def kingsPhase (k n : ℕ) : ℂ :=
  Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I *
      (AttackOnZeta.oddZeta k : ℂ) * (kingsPolynomial k n : ℂ))

/-- The prime von-Mangoldt weight in the residue class 1 modulo L. -/
def progressionPrimeWeight (L n : ℕ) : ℝ :=
  if n.Prime then
    ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod L) n
  else 0

/-- Real prime Dirichlet term, with the zero index explicitly removed. -/
def primeTerm (L n : ℕ) (sigma : ℝ) : ℝ :=
  if n = 0 then 0 else
    progressionPrimeWeight L n / (n : ℝ) ^ sigma

/-- Complex twisted prime Dirichlet term on the real axis. -/
def kingsPrimeTerm (k L n : ℕ) (sigma : ℝ) : ℂ :=
  if n = 0 then 0 else
    (progressionPrimeWeight L n : ℂ) * kingsPhase k n /
      (((n : ℝ) ^ sigma : ℝ) : ℂ)

/-- The untwisted positive prime Dirichlet series on the progression. -/
def primeSeries (L : ℕ) (sigma : ℝ) : ℝ :=
  ∑' n : ℕ, primeTerm L n sigma

/-- The KINGS-twisted prime logarithmic derivative series on the real axis. -/
def kingsPrimeSeries (k L : ℕ) (sigma : ℝ) : ℂ :=
  ∑' n : ℕ, kingsPrimeTerm k L n sigma

/-- The prime Euler-product term, without the logarithmic derivative. -/
def kingsEulerTerm (k L n : ℕ) (s : ℂ) : ℂ :=
  if n.Prime ∧ (n : ZMod L) = 1 then
    kingsPhase k n / (n : ℂ) ^ s
  else 0

/--
A strong KGRH slice is an analytic, zero-free continuation of the actual
KINGS prime product. The Euler-product identity fixes the object being
continued; it is not an extra conjecture.
-/
structure StrongKGRHSlice (k L : ℕ) where
  modulus_ge_two : 2 ≤ L
  K : ℂ → ℂ
  analytic : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → AnalyticAt ℂ K s
  zeroFree : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → K s ≠ 0
  eulerProduct : ∀ s : ℂ, 1 < s.re →
    K s = Complex.exp
      ((L.totient : ℂ) * ∑' n : ℕ, kingsEulerTerm k L n s)

/-- The logarithmic derivative of the continued KINGS product. -/
def logDerivative {k L : ℕ} (H : StrongKGRHSlice k L) (s : ℂ) : ℂ :=
  -(deriv H.K s) / H.K s

/--
BX10: differentiated Euler-product bridge.

The summability and derivative identity are ordinary consequences of the
Euler product on Re(s)>1. They are explicit theorem-provider obligations,
not conjectural inputs.
-/
structure KGRHLogDerivativeBridge {k L : ℕ}
    (H : StrongKGRHSlice k L) : Prop where
  realSummable : ∀ sigma : ℝ, 1 < sigma →
    Summable (fun n : ℕ => primeTerm L n sigma)
  complexSummable : ∀ sigma : ℝ, 1 < sigma →
    Summable (fun n : ℕ => kingsPrimeTerm k L n sigma)
  derivativeAgreement : ∀ sigma : ℝ, 1 < sigma →
    logDerivative H (sigma : ℂ) =
      (L.totient : ℂ) * kingsPrimeSeries k L sigma

/-- CX03: strong KGRH on an unbounded cofinal factorial family. -/
def KGRHStrongCofinal : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ J : ℕ, 2 ≤ J →
    ∃ j : ℕ, J ≤ j ∧ Nonempty (StrongKGRHSlice k j.factorial)

/-- The family of BX10 theorem providers for all selected KGRH slices. -/
def BX10Family : Prop :=
  ∀ k L : ℕ, ∀ H : StrongKGRHSlice k L, KGRHLogDerivativeBridge H

/-- The minimal strong-KGRH cofinal hypothesis needed for zeta(7), namely k=3. -/
def KGRHStrongCofinalSeven : Prop :=
  ∀ J : ℕ, 2 ≤ J →
    ∃ j : ℕ, J ≤ j ∧ Nonempty (StrongKGRHSlice 3 j.factorial)

/-- The minimal differentiated-Euler-product provider family needed for zeta(7). -/
def BX10SevenFamily : Prop :=
  ∀ L : ℕ, ∀ H : StrongKGRHSlice 3 L, KGRHLogDerivativeBridge H

/-- The universal KGRH admission supplies its zeta(7) slice. -/
theorem KGRHStrongCofinal.toSeven
    (h : KGRHStrongCofinal) : KGRHStrongCofinalSeven := by
  intro J hJ
  exact h 3 (by norm_num) J hJ

/-- The universal BX10 provider supplies the zeta(7) slice. -/
theorem BX10Family.toSeven
    (h : BX10Family) : BX10SevenFamily := by
  intro L H
  exact h 3 L H

/-- The prime progression weight is nonnegative. -/
theorem progressionPrimeWeight_nonneg (L n : ℕ) :
    0 ≤ progressionPrimeWeight L n := by
  unfold progressionPrimeWeight
  split_ifs with hp
  · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg (1 : ZMod L) n
  · exact le_rfl

/-- The exponent-one prime progression series is not summable.

This is the existing Mathlib theorem on the von-Mangoldt function in an
invertible residue class, specialized to the unit class 1 modulo L.
-/
theorem progressionPrimeWeights_notSummable (L : ℕ) (hL : 2 ≤ L) :
    ¬ Summable (fun n : ℕ =>
      progressionPrimeWeight L n / (n : ℝ)) := by
  letI : NeZero L := ⟨by omega⟩
  simpa [progressionPrimeWeight] using
    (ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div
      (a := (1 : ZMod L)) isUnit_one)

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
