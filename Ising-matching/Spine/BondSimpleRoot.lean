import Spine.BondBernoulliDerivative
import Spine.BondRationalPolynomial
import Spine.BondFactorization
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
open Filter Topology
namespace IsingMatching
theorem BOND_SELECTED_ACTIVITY_POS (n : ℕ) : 0 < selectedBondActivity n := by
  unfold selectedBondActivity IsingCriticality.activityOfProbability
  exact div_pos (selectedBondRoot_mem n).1 (sub_pos.mpr (selectedBondRoot_mem n).2)
theorem BOND_ACTIVITY_DERIV (v : ℝ) (hv : 0 < v) :
    HasDerivAt IsingCriticality.probabilityOfActivity (1/(1+v)^2) v := by
  have hi := hasDerivAt_id v
  have hc := hasDerivAt_const v (1 : ℝ)
  have ha : HasDerivAt (fun x : ℝ => 1+x) (0+1) v := HasDerivAt.add hc hi
  have hn : 1+v ≠ 0 := by linarith
  have hd := HasDerivAt.div hi ha hn
  convert hd using 1 <;> first | rfl | (simp [id, IsingCriticality.probabilityOfActivity] <;> ring)
theorem BOND_W_DIFFERENTIABLE_AT (R : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    DifferentiableAt ℝ (bondW R) p := by
  obtain ⟨D,hD,hd⟩ := BERNOULLI_HAS_DERIV_NONNEG (bondEdges R) (bondIndicator R) p hp (BOND_INDICATOR_MONOTONE R)
  have heq : bondW R = bernoulliExpectation (bondEdges R) (bondIndicator R) := by
    funext x
    exact BOND_EXPECTATION_IDENTITY R x
  rw [heq]
  exact hd.differentiableAt
noncomputable def bondH (R : ℕ) (v : ℝ) : ℝ :=
  ((R : ℝ)+1)*bondW R (IsingCriticality.probabilityOfActivity v)-1
theorem BOND_SELECTED_H_ZERO (n : ℕ) : bondH (n+1) (selectedBondActivity n) = 0 := by
  have h := BOND_F_FACTORIZATION (n+1) (selectedBondActivity n) (BOND_SELECTED_ACTIVITY_POS n).le
  rw [BOND_ALGEBRAIC_ROOT_REALIZATION] at h
  have hz := BOND_PARTITION_POS (n+1) (selectedBondActivity n) (BOND_SELECTED_ACTIVITY_POS n).le
  exact (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt hz)
theorem BOND_SELECTED_SIMPLE_ROOT (n : ℕ) :
    0 < deriv (bondF (n+1)) (selectedBondActivity n) := by
  let R := n+1
  let v := selectedBondActivity n
  have hv : 0 < v := BOND_SELECTED_ACTIVITY_POS n
  have hp : IsingCriticality.probabilityOfActivity v ∈ Set.Ioo 0 1 :=
    ⟨IsingCriticality.probabilityOfActivity_pos hv,(IsingCriticality.probabilityOfActivity_mem_Ico hv.le).2⟩
  have hw := BOND_W_DIFFERENTIABLE_AT R _ ⟨hp.1.le,hp.2.le⟩
  have hwpos := BOND_DERIVATIVE_POS R (by dsimp [R]; omega) _ hp
  have hc := hw.hasDerivAt.comp v (BOND_ACTIVITY_DERIV v hv)
  have hh : HasDerivAt (bondH R) (((R:ℝ)+1)*(deriv (bondW R) (IsingCriticality.probabilityOfActivity v)*(1/(1+v)^2))) v := by
    unfold bondH
    have hm := hc.const_mul ((R:ℝ)+1)
    have hk := hasDerivAt_const v (1 : ℝ)
    convert HasDerivAt.sub hm hk using 1 <;> first | rfl | ring
  have hz : DifferentiableAt ℝ (bondZ R) v := by
    unfold bondZ
    fun_prop
  have hprod := hz.hasDerivAt.mul hh
  have hzero : bondH R v = 0 := BOND_SELECTED_H_ZERO n
  rw [hzero,mul_zero,zero_add] at hprod
  have hf := hprod.congr_of_eventuallyEq (show bondF R =ᶠ[𝓝 v] (fun x => bondZ R x * bondH R x) from by
    filter_upwards [Ioi_mem_nhds hv] with x hx
    exact BOND_F_FACTORIZATION R x hx.le)
  change 0 < deriv (bondF R) v
  rw [hf.deriv]
  have hzpos := BOND_PARTITION_POS R v hv.le
  positivity
end IsingMatching
