import PAdmissionOZIConditional.Spine.KINGSCore

namespace PAdmissionOZIConditional

/-- A zero-free continuation of the fixed KINGS product at one
polynomial observable and one factorial progression modulus. -/
structure ZeroFreeKINGSContinuationWitness
    (P : OddZetaPoly) (j : ℕ) where
  continuation : ℂ → ℂ
  initialAnalytic : KINGSInitialAnalyticCertificate P j
  analytic :
    AnalyticOnNhd ℂ continuation
      {z : ℂ | (1 / 2 : ℝ) < z.re}
  zeroFree :
    ∀ z : ℂ, (1 / 2 : ℝ) < z.re → continuation z ≠ 0
  agreesWithInitialProduct :
    ∀ z : ℂ, 1 < z.re →
      oddZetaKingsProduct P j z = continuation z

/-- C₀: cofinally many factorial moduli admit a zero-free continuation
of the actual KINGS product for every nonconstant polynomial observable. -/
def StrongPolynomialKGRHZeroFreeCofinal : Prop :=
  ∀ P : OddZetaPoly, NonconstantObservable P →
    ∀ J : ℕ, 2 ≤ J →
      ∃ j : ℕ, J ≤ j ∧
        Nonempty (ZeroFreeKINGSContinuationWitness P j)

/-- The normalized Abelian limit of the fixed KINGS prime Dirichlet series. -/
def WeakAbelianLimit (D : ℝ → ℂ) : Prop :=
  Filter.Tendsto
    (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ) * D σ)
    (nhdsWithin 1 (Set.Ioi 1))
    (𝓝 (0 : ℂ))

/-- B is now tied to the actual, fixed KINGS logarithmic-derivative
series. It is no longer existential over an arbitrary function D. -/
def HasZeroWeakKINGSResidue (P : OddZetaPoly) (j : ℕ) : Prop :=
  WeakAbelianLimit (oddZetaKingsLogDerivative P j)

/-- B: cofinally many moduli admit zero normalized residue for the
actual KINGS prime series. -/
def WeakPolynomialKingsAdmission : Prop :=
  ∀ P : OddZetaPoly, NonconstantObservable P →
    ∀ J : ℕ, 2 ≤ J →
      ∃ j : ℕ, J ≤ j ∧ HasZeroWeakKINGSResidue P j


/-- Classical fixed-modulus PNT-AP provider: the untwisted normalized
KINGS logarithmic derivative has residue one at s=1. -/
def UntwistedKINGS_PNT_AP : Prop :=
  ∀ j : ℕ, 2 ≤ j →
    Filter.Tendsto
      (fun σ : ℝ =>
        ((σ - 1 : ℝ) : ℂ) *
          oddZetaKingsUntwistedLogDerivative j σ)
      (nhdsWithin 1 (Set.Ioi 1))
      (𝓝 (1 : ℂ))

end PAdmissionOZIConditional
