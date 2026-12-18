import PAdmissionOZI.Spine.ConcreteOddZeta

/-!
The concrete polynomial KINGS Euler-type exponential and its formal
logarithmic-derivative Dirichlet series.

The definitions are literal. Analytic convergence, termwise
differentiation, continuation and zero-freeness are separate obligations.
-/

noncomputable section

namespace PAdmissionOZI

/-- The linear KINGS phase attached to a real polynomial observable. -/
def kingsPhase (α : ℝ) (p : ℕ) : ℂ :=
  Complex.exp
    (((2 * Real.pi : ℝ) : ℂ) * Complex.I *
      (α : ℂ) * ((p - 1 : ℕ) : ℂ))

/-- Prime-progression selector for p ≡ 1 (mod L). -/
def inKingsProgression (L p : ℕ) : Prop :=
  Nat.Prime p ∧ p % L = 1 % L

/-- The unweighted prime Dirichlet term. -/
def kingsPrimeTerm (α : ℝ) (L : ℕ) (s : ℂ) (p : ℕ) : ℂ :=
  if inKingsProgression L p then
    kingsPhase α p * (p : ℂ) ^ (-s)
  else
    0

/-- The polynomially twisted KINGS logarithmic Euler series. -/
def kingsLogSeries (α : ℝ) (L : ℕ) (s : ℂ) : ℂ :=
  (Nat.totient L : ℂ) *
    ∑' p : ℕ, kingsPrimeTerm α L s p

/-- The KINGS exponential product, initially intended on Re(s)>1. -/
def kingsProduct (α : ℝ) (L : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (kingsLogSeries α L s)

/-- The formal logarithmic-derivative prime term. -/
def kingsLogDerivativeTerm
    (α : ℝ) (L : ℕ) (σ : ℝ) (p : ℕ) : ℂ :=
  if inKingsProgression L p then
    (Nat.totient L : ℂ) *
      (Real.log (p : ℝ) : ℂ) *
      kingsPhase α p *
      (p : ℂ) ^ (-(σ : ℂ))
  else
    0

/-- The concrete KINGS prime Dirichlet series on the real parameter σ.
    The tsum is a definition; its absolute convergence for σ>1 is a
    separate theorem still to be supplied. -/
def kingsLogDerivativeSeries
    (α : ℝ) (L : ℕ) (σ : ℝ) : ℂ :=
  ∑' p : ℕ, kingsLogDerivativeTerm α L σ p

/-- The actual value-only KINGS logarithmic derivative attached to a
    finite odd-zeta polynomial observable and factorial modulus j!. -/
def oddZetaKingsLogDerivative
    (f : OddZetaObservable) (j : ℕ) (σ : ℝ) : ℂ :=
  kingsLogDerivativeSeries
    (oddZetaEval f.1) (Nat.factorial j) σ

/-- The concrete value-only observable system, now using the literal
    factorial-progression prime Dirichlet series. -/
def concreteOddZetaObservableSystem : ObservableSystem :=
  oddZetaObservableSystem
    (fun f j s => kingsProduct (oddZetaEval f.1) (Nat.factorial j) s)
    oddZetaKingsLogDerivative

end PAdmissionOZI
