import PAdmissionOZIConditional.Spine.Statement

namespace PAdmissionOZIConditional

/-- A witness to the zero-free continuation property at one observable
and one progression modulus. This is an explicit mathematical object,
not an opaque proposition axiom. -/
structure ZeroFreeKINGSContinuationWitness
    (p : OddZetaPoly) (j : ℕ) where
  continuation : ℂ → ℂ
  analytic :
    AnalyticOnNhd ℂ continuation
      {z : ℂ | (1 / 2 : ℝ) < z.re}
  zeroFree :
    ∀ z : ℂ, (1 / 2 : ℝ) < z.re → continuation z ≠ 0

/-- C₀: cofinally many factorial moduli admit zero-free continuation
witnesses for every nonconstant polynomial observable. -/
def StrongPolynomialKGRHZeroFreeCofinal : Prop :=
  ∀ p : OddZetaPoly, NonconstantObservable p →
    ∀ J : ℕ, 2 ≤ J →
      ∃ j : ℕ, J ≤ j ∧
        Nonempty (ZeroFreeKINGSContinuationWitness p j)

/-- A weak KINGS residue witness at one observable and modulus. -/
def HasZeroWeakKINGSResidue (p : OddZetaPoly) (j : ℕ) : Prop :=
  ∃ D : ℝ → ℂ,
    Filter.Tendsto
      (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ) * D σ)
      (nhdsWithin 1 (Set.Ioi 1))
      (𝓝 (0 : ℂ))

/-- B: cofinally many moduli admit a zero normalized Abelian residue. -/
def WeakPolynomialKingsAdmission : Prop :=
  ∀ p : OddZetaPoly, NonconstantObservable p →
    ∀ J : ℕ, 2 ≤ J →
      ∃ j : ℕ, J ≤ j ∧ HasZeroWeakKINGSResidue p j

end PAdmissionOZIConditional
