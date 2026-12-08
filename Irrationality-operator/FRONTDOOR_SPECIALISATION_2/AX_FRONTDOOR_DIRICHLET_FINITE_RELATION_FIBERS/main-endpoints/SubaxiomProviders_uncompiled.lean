import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.supplication_05.OptionScalarTransfer_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.SUBSPINE.SubAxioms_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.ConditionalMain_uncompiled

/-!
# AX06: theorem-backed candidates for the three explicit sub-axioms

This module deliberately remains outside the isolated conditional work-check
root. It connects the initial analytic construction to the exact frozen
subspine hypotheses. It is not a native work pass.
-/

noncomputable section
namespace NumberTheory.FrontdoorSpecialisation2

theorem ax06_sa01_provider
    (h04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (h05 : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE) :
    AX06_SA01_SIGNED_EXPANSION := by
  intro b σ hb hs ht g c d j hpre
  exact ax06_affine_difference_split hb hs ht h04 h05 g c d j hpre

theorem ax06_sa02_provider
    (h03 : DirichletShiftLeadingCoefficient)
    (h04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (h05 : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE) :
    AX06_SA02_LATE_DOMINANCE := by
  intro b σ hb hs ht g hg
  obtain ⟨N, J, hN, ha, hbounds⟩ := ax06_late_digit_bounds hb hs ht h03 h04 h05 g hg
  refine ⟨J, ?_⟩
  intro c d j hj hne
  obtain ⟨hfirst, htail⟩ := hbounds c d j hj hne
  let q : ℝ := (NumberTheory.Frontdoor.denom b (j + 1) : ℝ)
  let p : ℝ := (N : ℝ) ^ (2 * (j + 1))
  let a : ℝ := ‖relationCoefficient g N‖
  have hq : 0 < q := NumberTheory.Frontdoor.denom_cast_positive b (j + 1)
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 < p := pow_pos hNp _
  have ha0 : 0 < a := norm_pos_iff.mpr ha
  have hpos : 0 < a / (4 * q * p) :=
    div_pos ha0 (mul_pos (mul_pos (by norm_num) hq) hp)
  have hhalf : a / (2 * q * p) = 2 * (a / (4 * q * p)) := by
    field_simp [hq.ne', hp.ne'] <;> ring
  change a / (2 * q * p) ≤ ‖ax06DifferenceTerm g c d j‖ at hfirst
  change ‖ax06DifferenceTail g c d j‖ ≤ a / (4 * q * p) at htail
  change ‖ax06DifferenceTail g c d j‖ < ‖ax06DifferenceTerm g c d j‖
  linarith only [hfirst, htail, hpos, hhalf]

theorem ax06_sa03_provider (K : Type*) [Field K] [Algebra K ℂ] :
    AX06_SA03_OPTION_SCALAR_IDENTITY K := by
  intro b σ h c
  exact ax06_option_linearCombination_eq K h c

/-- Eliminate the three local sub-axioms by theorem providers. The original
AX03-output, AX04 and AX05 binders are retained in the AX06 proposition. -/
theorem ax06_via_subaxiom_providers (K : Type*) [Field K] [Algebra K ℂ] :
    AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS K :=
  ax06_of_subaxioms K ax06_sa01_provider ax06_sa02_provider (ax06_sa03_provider K)

end NumberTheory.FrontdoorSpecialisation2
