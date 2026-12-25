import Spine.PCDPhysical.AnalyticConvergence
import Mathlib.Topology.Algebra.Polynomial

/-! PreLean: exact analytic receiver for the algebraicity target.
The residual hypothesis is a genuine open arithmetic condition.
This does not assert that a convergent sequence of algebraic roots
has an algebraic limit. -/
namespace IsingMatching.PC31Physical
open Filter Topology
open scoped BigOperators

def criticalAlgebraicity : Prop :=
  ∃ P : Polynomial ℚ, P ≠ 0 ∧
    P.eval₂ (algebraMap ℚ ℝ) physicalPC31 = 0

theorem PC31_POLYNOMIAL_RESIDUAL_LIMIT (P : Polynomial ℚ) :
    Tendsto (fun j => P.eval₂ (algebraMap ℚ ℝ) (pc31AnalyticRoot j))
      atTop (𝓝 (P.eval₂ (algebraMap ℚ ℝ) physicalPC31)) := by
  have hc : Continuous (fun x : ℝ => P.eval₂ (algebraMap ℚ ℝ) x) :=
    P.continuous_eval₂ (algebraMap ℚ ℝ)
  exact hc.continuousAt.tendsto.comp PC31_ADAPTIVE_ANALYTIC_TENDSTO

theorem PC31_ALGEBRAIC_IFF_RESIDUAL :
    criticalAlgebraicity ↔
      ∃ P : Polynomial ℚ, P ≠ 0 ∧
        Tendsto (fun j => P.eval₂ (algebraMap ℚ ℝ) (pc31AnalyticRoot j))
          atTop (𝓝 (0 : ℝ)) := by
  constructor
  · rintro ⟨P, hP, hzero⟩
    refine ⟨P, hP, ?_⟩
    rw [← hzero]
    exact PC31_POLYNOMIAL_RESIDUAL_LIMIT P
  · rintro ⟨P, hP, hlim⟩
    exact ⟨P, hP, tendsto_nhds_unique (PC31_POLYNOMIAL_RESIDUAL_LIMIT P) hlim⟩

/-- One finite set of nonzero donor polynomials suffices; no fixed
factor needs to be selected before the limit. -/
theorem PC31_FINITE_PRODUCT_RESIDUAL
    (S : Finset (Polynomial ℚ))
    (hS : ∀ P ∈ S, P ≠ 0)
    (hlim : Tendsto (fun j =>
      (∏ P ∈ S, P).eval₂ (algebraMap ℚ ℝ) (pc31AnalyticRoot j))
      atTop (𝓝 (0 : ℝ))) :
    criticalAlgebraicity := by
  apply PC31_ALGEBRAIC_IFF_RESIDUAL.mpr
  exact ⟨∏ P ∈ S, P, Finset.prod_ne_zero_iff.mpr hS, hlim⟩

#print axioms PC31_POLYNOMIAL_RESIDUAL_LIMIT
#print axioms PC31_ALGEBRAIC_IFF_RESIDUAL
#print axioms PC31_FINITE_PRODUCT_RESIDUAL
end IsingMatching.PC31Physical
