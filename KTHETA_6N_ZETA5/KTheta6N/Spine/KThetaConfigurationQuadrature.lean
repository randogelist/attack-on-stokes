import KTheta6N.Spine.KThetaConfigurationWeight

/-!
Concrete Riemann-sum comparison for the frozen compact configuration.
This module is a candidate pending external compilation and axiom audit.
It does not establish the logarithmic-energy or configuration endpoint.
-/

open Finset MeasureTheory
open scoped BigOperators

namespace KTheta.ConfigurationQuadrature
noncomputable section

/-- The exact frozen continuous external field before the linear weight. -/
def logField (x : ℝ) : ℝ :=
  5 * (∫ u in (0:ℝ)..(1/8:ℝ), Real.log (x^2 + u^2)) -
    (∫ u in (0:ℝ)..(1:ℝ), Real.log (x^2 + u^2))

/-- The finite logarithmic factor dictated by the compact numerator and
retained denominator. -/
def logRows (n : ℕ) (x : ℝ) : ℝ :=
  5 * (∑ j ∈ range n,
    Real.log (x^2 + (((j:ℝ)+1)/(8*(n:ℝ)))^2)) -
  (∑ j ∈ range (8*n),
    Real.log (x^2 + (((j:ℝ)+1)/(8*(n:ℝ)))^2))

/-- The audited two-sided monotone quadrature lemmas give the exact
per-node upper bound used by the compact-family configuration argument. -/
theorem logRows_le (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 < x) :
    logRows n x ≤ 8*(n:ℝ)*logField x +
      10*Real.log (16*(n:ℝ)) + 10 := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hK : (1:ℝ) ≤ 8*(n:ℝ) := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hKpos : (0:ℝ) < 8*(n:ℝ) := by positivity
  have hsmall : (n:ℝ)/(8*(n:ℝ)) = (1/8:ℝ) := by
    field_simp
  have hfull : ((8*n:ℕ):ℝ)/(8*(n:ℝ)) = (1:ℝ) := by
    push_cast
    field_simp
  have hupper := Stage3.Arch.sum_log_le_integral (t := x^2) (by positivity)
    (K := 8*(n:ℝ)) hK (m := n) hn (by nlinarith)
  rw [hsmall] at hupper
  have hlog : Real.log (2 * (8 * (n : ℝ))) = Real.log (16 * (n : ℝ)) := by
    congr 1 <;> ring
  rw [hlog] at hupper
  have hlower := Stage3.Arch.integral_le_sum_log (t := x^2) (by positivity)
    (K := 8*(n:ℝ)) hKpos (8*n)
  rw [hfull] at hlower
  unfold logRows logField
  nlinarith

/-- The per-node comparison can be summed over the actual matrix-size node
set without adding an average or an asymptotic hypothesis. -/
theorem sum_logRows_le (n : ℕ) (hn : 0 < n) (x : Fin (6*n) → ℝ)
    (hx : ∀ i, 0 < x i) :
    (∑ i, logRows n (x i)) ≤
      ∑ i, (8*(n:ℝ)*logField (x i) +
        10*Real.log (16*(n:ℝ)) + 10) := by
  apply Finset.sum_le_sum
  intro i hi
  exact logRows_le n hn (x i) (hx i)

end
end KTheta.ConfigurationQuadrature
