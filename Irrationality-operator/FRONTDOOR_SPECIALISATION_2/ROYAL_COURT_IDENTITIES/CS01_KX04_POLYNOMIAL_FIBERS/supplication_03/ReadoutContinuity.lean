import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS01_KX04_POLYNOMIAL_FIBERS.supplication_02.CodingHomeomorph
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_03.CoordinateDisplacementProvider
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.NormNum

/-! Royal Court: prepared proof source, native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators


theorem cs01_code_readout_continuous (b : ℕ) (σ : ℝ) (hb : 2 ≤ b)
    (i : DirichletLIndex) :
    Continuous (fun c : FrontdoorCode b σ => dirichletLSeries b σ c i) := by
  have hdenom : Summable (fun j : ℕ => 1 / (denom b j : ℝ)) := by
    simpa only [Real.rpow_neg_one, one_div] using
      summable_denom_rpow_neg b hb 1 (by norm_num)
  have hmaj := hdenom.mul_right dirichletLBound
  have hseries : Continuous (fun c : FrontdoorCode b σ =>
      ∑' j : ℕ, dirichletLTerm b σ c i j) := by
    apply continuous_tsum (u := fun j : ℕ =>
      (1 / (denom b j : ℝ)) * dirichletLBound) ?_ hmaj
    · intro j
      change Continuous (fun c : FrontdoorCode b σ =>
        ((c.val j : ℂ) / (denom b (j+1) : ℂ)) * dirichletLValue i (j+1))
      exact (continuous_of_discreteTopology : Continuous (fun k : ℕ =>
        ((k : ℂ) / (denom b (j+1) : ℂ)) * dirichletLValue i (j+1))).comp
        ((continuous_apply j).comp continuous_subtype_val)
    · intro j c
      rw [ax04_term_norm_eq]
      exact (mul_le_mul_of_nonneg_left (ax03_value_uniform_bound i (j+1))
        (variableTerm_nonneg b c.val j)).trans
        (mul_le_mul_of_nonneg_right (variableTerm_le_inv_denom b σ c.val c.property j)
          kx03_LBound_nonneg)
  change Continuous (fun c : FrontdoorCode b σ => dirichletLValue i 0 +
    ∑' j : ℕ, dirichletLTerm b σ c i j)
  exact continuous_const.add hseries

theorem cs01_real_readout_continuousOn (b : ℕ) (σ : ℝ) (hb : 2 ≤ b)
    (hs : 0 ≤ σ) (ht : σ ≤ 1) (i : DirichletLIndex) :
    ContinuousOn (fun x : ℝ => rcReadout b σ hb hs ht x i) (H b σ) := by
  classical
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun x : H b σ => rcReadout b σ hb hs ht x.val i)
  have he := (cs01_code_readout_continuous b σ hb i).comp
    (rcCodeHomeomorph b σ hb hs ht).symm.continuous
  have hfun : (fun x : H b σ => rcReadout b σ hb hs ht x.val i) =
      (fun x : H b σ => dirichletLSeries b σ
        ((rcCodeHomeomorph b σ hb hs ht).symm x) i) := by
    funext x
    simp [rcReadout, x.property]
  rw [hfun]
  exact he

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
