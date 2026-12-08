import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.SubAxioms_uncompiled

/-! Conditional AX04 assembly, independent of unfinished proof candidates.
The three local sub-axioms are explicit proposition arguments. -/

noncomputable section
open scoped BigOperators LSeries.notation
namespace NumberTheory.FrontdoorSpecialisation2

theorem ax04_subspine_uniform_bound
    (hCubic : AX04_CubicMajorant) (hInner : AX04_InnerComparison)
    (i : DirichletLIndex) (r : ℕ) :
    ‖dirichletLValue i r‖ ≤ dirichletLBound := by
  change ‖∑' n : ℕ, LSeries.term (↗(i.primitive.character))
    ((2 * i.weight + 1 + 2 * r : ℕ) : ℂ) n‖ ≤ dirichletLBound
  exact tsum_of_norm_bounded hCubic (hInner i r)

theorem ax04_subspine_outer_norm_summable
    (hCubic : AX04_CubicMajorant) (hInner : AX04_InnerComparison)
    (hDigit : AX04_DigitNorm)
    (b : ℕ) (σ : ℝ) (hb : 2 ≤ b)
    (c : FrontdoorCode b σ) (i : DirichletLIndex) :
    Summable (fun j : ℕ => ‖dirichletLTerm b σ c i j‖) := by
  have hd := NumberTheory.Frontdoor.variable_series_summable b hb σ c.val c.property
  have hm := hd.mul_left dirichletLBound
  refine hm.of_norm_bounded ?_
  intro j
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hDigit b σ c i j]
  calc
    _ ≤ NumberTheory.Frontdoor.variableTerm b c.val j * dirichletLBound :=
      mul_le_mul_of_nonneg_left (ax04_subspine_uniform_bound hCubic hInner i (j + 1))
        (NumberTheory.Frontdoor.variableTerm_nonneg b c.val j)
    _ = _ := mul_comm _ _

/-- The frozen AX04 endpoint from three narrower local obligations. -/
theorem ax04_of_subaxioms
    (hCubic : AX04_CubicMajorant) (hInner : AX04_InnerComparison)
    (hDigit : AX04_DigitNorm) :
    AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY where
  uniform_bound := ax04_subspine_uniform_bound hCubic hInner
  normSummable := by
    intro b σ hb _ _ c i
    exact ax04_subspine_outer_norm_summable hCubic hInner hDigit b σ hb c i
  summable := by
    intro b σ hb _ _ c i
    exact (ax04_subspine_outer_norm_summable hCubic hInner hDigit b σ hb c i).of_norm

end NumberTheory.FrontdoorSpecialisation2
