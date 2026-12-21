import QQRH_PartB.Spine.GaussianKernel

/-! The real integral estimate used in the Abel reduction. -/

set_option autoImplicit false
namespace QQRHPrimeRootArithmetic.PartB
open MeasureTheory
noncomputable section

def sourceMajorant (A S T x : ℝ) : ℝ :=
  A * (x * Real.log (x*T) ^ 2 / T + Real.log x + S) + 2 * Real.sqrt x

def gaussianBudget (A S T : ℝ) (m h : ℕ) (b : Bool) : ℝ :=
  let X := primeCut m
  let f := gaussWeight m h b
  |exactMain m h b + ∫ x in T..X, deriv f x * x| +
    f X * (Real.log 4 * X) +
    (∫ x in (1 : ℝ)..T, |deriv f x| * (Real.log 4 * x)) +
    (∫ x in T..X, |deriv f x| * sourceMajorant A S T x)

/-- A sufficient analytic estimate. Everything here uses only the real
    Gaussian, an integer cutoff, logarithms and the indicated integrals. -/
def GaussianBudget : Prop :=
  ∀ A S : ℝ, 0 < A → ∃ N : ℕ, ∀ m ≥ N, ∀ h ∈ widths m, ∀ b : Bool,
    ∃ T : ℝ, (40 : ℝ) ^ 8 ≤ T ∧ T ≤ primeCut m ∧ gaussianBudget A S T m h b ≤ 3

end
end QQRHPrimeRootArithmetic.PartB
