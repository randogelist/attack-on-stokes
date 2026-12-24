import Spine.BondSimpleRoot
import Spine.BondInverseEquation
namespace IsingMatching
theorem BOND_POSITIVE_ACTIVITY_DERIV (R : ℕ) (hR : 0 < R) (v : ℝ) (hv : 0 < v) :
    0 < deriv (bondH R) v := by
  have hp : IsingCriticality.probabilityOfActivity v ∈ Set.Ioo 0 1 :=
    ⟨IsingCriticality.probabilityOfActivity_pos hv,(IsingCriticality.probabilityOfActivity_mem_Ico hv.le).2⟩
  have hw := BOND_W_DIFFERENTIABLE_AT R _ ⟨hp.1.le,hp.2.le⟩
  have hwpos := BOND_DERIVATIVE_POS R hR _ hp
  have hc := hw.hasDerivAt.comp v (BOND_ACTIVITY_DERIV v hv)
  have hh : HasDerivAt (bondH R) (((R:ℝ)+1)*(deriv (bondW R) (IsingCriticality.probabilityOfActivity v)*(1/(1+v)^2))) v := by
    unfold bondH
    have hm := hc.const_mul ((R:ℝ)+1)
    have hk := hasDerivAt_const v (1 : ℝ)
    convert HasDerivAt.sub hm hk using 1 <;> first | rfl | ring
  rw [hh.deriv]
  positivity
theorem BOND_SIEGEL_FINITE_FOUNDATION (n : ℕ) :
    Polynomial.eval₂ (algebraMap ℚ ℝ) (selectedBondActivity n) (bondFPolynomial (n+1)) = 0 ∧
    0 < deriv (fun v : ℝ => Polynomial.eval₂ (algebraMap ℚ ℝ) v (bondFPolynomial (n+1))) (selectedBondActivity n) := by
  refine ⟨BOND_RATIONAL_POLYNOMIAL_ROOT n, ?_⟩
  have heq : (fun v : ℝ => Polynomial.eval₂ (algebraMap ℚ ℝ) v (bondFPolynomial (n+1))) = bondF (n+1) := by
    funext v
    exact BOND_F_POLYNOMIAL_EVAL (n+1) v
  rw [heq]
  exact BOND_SELECTED_SIMPLE_ROOT n
end IsingMatching
