import PAdmissionOZIConditional.Spine.Statement

/-!
The fixed arithmetic KINGS observable used by the conditional closure.
Unlike an existential residue witness, these functions are fixed by the
odd-zeta polynomial and factorial progression modulus.
-/

noncomputable section

namespace PAdmissionOZIConditional

/-- Linear phase on the prime p attached to a real observable value. -/
def kingsPhase (α : ℝ) (p : ℕ) : ℂ :=
  Complex.exp
    (((2 * Real.pi : ℝ) : ℂ) * Complex.I *
      (α : ℂ) * ((p - 1 : ℕ) : ℂ))

/-- The selected prime progression p = 1 mod L. -/
def inKingsProgression (L p : ℕ) : Prop :=
  Nat.Prime p ∧ (p : ZMod L) = 1

/-- The actual prime term in the KINGS logarithmic Euler series. -/
def kingsPrimeTerm (α : ℝ) (L : ℕ) (s : ℂ) (p : ℕ) : ℂ :=
  if inKingsProgression L p then
    kingsPhase α p * (p : ℂ) ^ (-s)
  else
    0

/-- The literal logarithmic Euler series defining the KINGS product. -/
def kingsLogSeries (α : ℝ) (L : ℕ) (s : ℂ) : ℂ :=
  (Nat.totient L : ℂ) *
    ∑' p : ℕ, kingsPrimeTerm α L s p

/-- The fixed KINGS exponential product. -/
def kingsProduct (α : ℝ) (L : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (kingsLogSeries α L s)

/-- The logarithmically weighted prime term. -/
def kingsLogDerivativeTerm
    (α : ℝ) (L : ℕ) (s : ℂ) (p : ℕ) : ℂ :=
  if inKingsProgression L p then
    (Nat.totient L : ℂ) *
      (Real.log (p : ℝ) : ℂ) *
      kingsPhase α p *
      (p : ℂ) ^ (-s)
  else
    0

/-- The fixed prime Dirichlet series; convergence is a separate theorem. -/
def kingsLogDerivativeSeries
    (α : ℝ) (L : ℕ) (s : ℂ) : ℂ :=
  ∑' p : ℕ, kingsLogDerivativeTerm α L s p

/-- Specialization to the odd-zeta polynomial and factorial modulus. -/
def oddZetaKingsProduct
    (P : OddZetaPoly) (j : ℕ) (s : ℂ) : ℂ :=
  kingsProduct (oddZetaEval P) (Nat.factorial j) s

/-- The actual KINGS logarithmic derivative, not an arbitrary witness. -/
def oddZetaKingsLogDerivative
    (P : OddZetaPoly) (j : ℕ) (σ : ℝ) : ℂ :=
  kingsLogDerivativeSeries
    (oddZetaEval P) (Nat.factorial j) (σ : ℂ)

/-- Initial analytic facts required for the literal KINGS product.
These are standard analytic obligations, not free choices of a Dirichlet
series. The product and derivative series are fixed above. -/
structure KINGSInitialAnalyticCertificate
    (P : OddZetaPoly) (j : ℕ) : Prop where
  logSeriesSummable :
    ∀ s : ℂ, 1 < s.re →
      Summable (fun p : ℕ =>
        kingsPrimeTerm (oddZetaEval P) (Nat.factorial j) s p)
  logSeriesAnalyticOnRightHalfPlane :
    AnalyticOnNhd ℂ
      (fun s : ℂ =>
        kingsLogSeries (oddZetaEval P) (Nat.factorial j) s)
      {s : ℂ | 1 < s.re}
  logDerivativeSeriesSummable :
    ∀ s : ℂ, 1 < s.re →
      Summable (fun p : ℕ =>
        kingsLogDerivativeTerm
          (oddZetaEval P) (Nat.factorial j) s p)
  productLogDerivativeIdentity :
    ∀ s : ℂ, 1 < s.re →
      kingsLogDerivativeSeries
        (oddZetaEval P) (Nat.factorial j) s =
        -deriv (fun z : ℂ => oddZetaKingsProduct P j z) s /
          oddZetaKingsProduct P j s

end PAdmissionOZIConditional
