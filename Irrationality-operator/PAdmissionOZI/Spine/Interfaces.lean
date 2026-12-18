import Mathlib

namespace PAdmissionOZI

structure ObservableSystem where
  Observable : Type
  value : Observable → ℝ
  Nonconstant : Observable → Prop
  Algebraic : ℝ → Prop
  zero_algebraic : Algebraic 0
  twistedProduct : Observable → ℕ → ℂ → ℂ
  twistedLogDerivative : Observable → ℕ → ℝ → ℂ
  untwistedLogDerivative : ℕ → ℝ → ℂ
  rationalPhaseCollapse :
    ∀ f j a q, 0 < q →
      q ∣ Nat.factorial j →
      0 < Nat.factorial j →
      value f = (a : ℝ) / (q : ℝ) →
      ∀ σ : ℝ,
        twistedLogDerivative f j σ = untwistedLogDerivative j σ

def IsRationalValue (x : ℝ) : Prop :=
  ∃ a : ℤ, ∃ q : ℕ, 0 < q ∧ x = (a : ℝ) / (q : ℝ)

def WeakAbelianLimit (D : ℝ → ℂ) : Prop :=
  Tendsto
    (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ) * D σ)
    (nhdsWithin 1 (Set.Ioi 1))
    (𝓝 (0 : ℂ))

structure StrongKGRHCertificate
    (S : ObservableSystem) (f : S.Observable) (j : ℕ) where
  continuation : ℂ → ℂ
  holomorphicOnCriticalHalfPlane :
    AnalyticOnNhd ℂ continuation
      {z : ℂ | (1 / 2 : ℝ) < z.re}
  zeroFreeOnCriticalHalfPlane :
    ∀ z : ℂ, (1 / 2 : ℝ) < z.re → continuation z ≠ 0
  agreesWithInitialProduct :
    ∀ z : ℂ, 1 < z.re →
      S.twistedProduct f j z = continuation z
  initialProductLogDerivativeIdentity :
    ∀ σ : ℝ, 1 < σ →
      S.twistedLogDerivative f j σ =
        -deriv (fun z : ℂ => S.twistedProduct f j z) (σ : ℂ) /
          S.twistedProduct f j (σ : ℂ)
  continuedLogDerivative : ℂ → ℂ
  continuedLogDerivative_eq_logderiv :
    ∀ z : ℂ, (1 / 2 : ℝ) < z.re →
      continuedLogDerivative z =
        -deriv continuation z / continuation z
  continuedLogDerivativeAnalyticAtOne :
    AnalyticAt ℂ continuedLogDerivative 1
  agreesWithInitialLogDerivative :
    ∀ σ : ℝ, 1 < σ →
      S.twistedLogDerivative f j σ =
        continuedLogDerivative (σ : ℂ)

def StrongKGRHCofinal (S : ObservableSystem) : Prop :=
  ∀ f, S.Nonconstant f → ∀ J : ℕ, 2 ≤ J →
    ∃ j : ℕ, J ≤ j ∧ StrongKGRHCertificate S f j

def WeakKingsCofinal (S : ObservableSystem) : Prop :=
  ∀ f, S.Nonconstant f → ∀ J : ℕ, 2 ≤ J →
    ∃ j : ℕ, J ≤ j ∧
      WeakAbelianLimit (S.twistedLogDerivative f j)

def PolynomialObservableIrrationality (S : ObservableSystem) : Prop :=
  ∀ f, S.Nonconstant f → ¬ IsRationalValue (S.value f)

def PolynomialObservableTranscendence (S : ObservableSystem) : Prop :=
  ∀ f, S.Nonconstant f → ¬ S.Algebraic (S.value f)

def OZI (S : ObservableSystem) : Prop :=
  ∀ f, S.Nonconstant f → S.value f ≠ 0

structure FactorialCofinality where
  eventually_dvd_factorial :
    ∀ q : ℕ, 0 < q →
      ∃ J : ℕ, 2 ≤ J ∧
        ∀ j : ℕ, J ≤ j → q ∣ Nat.factorial j

/-- Every positive denominator divides all sufficiently large
    factorials; the lower bound two also keeps the KINGS modulus valid. -/
def natFactorialCofinality : FactorialCofinality where
  eventually_dvd_factorial := by
    intro q hq
    refine ⟨max 2 q, le_max_left _ _, ?_⟩
    intro j hj
    exact Nat.dvd_factorial hq (by omega)

structure PNTAbelianProvider (S : ObservableSystem) where
  untwistedAbelianLimit :
    ∀ j : ℕ, 2 ≤ j →
      Tendsto
        (fun σ : ℝ =>
          ((σ - 1 : ℝ) : ℂ) * S.untwistedLogDerivative j σ)
        (nhdsWithin 1 (Set.Ioi 1))
        (𝓝 (1 : ℂ))

def MinimalPolynomialComposition (S : ObservableSystem) : Prop :=
  ∀ f, S.Nonconstant f →
    S.Algebraic (S.value f) →
      ∃ g, S.Nonconstant g ∧ S.value g = 0

end PAdmissionOZI
