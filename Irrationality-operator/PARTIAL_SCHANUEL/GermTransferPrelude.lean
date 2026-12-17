import PARTIAL_SCHANUEL.Core_uncompiled
import Mathlib.Analysis.Analytic.IsolatedZeros

open Filter Set Topology

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

open NumberTheory.FrontdoorSpecialisation2.Hyper

/-- An eventual statement in the FDSP₂ right-half-plane filter is exactly
a statement holding on some complete right half-plane. -/
theorem rightHalf_eventually_iff {p : ℂ → Prop} :
    (∀ᶠ z in rightHalf, p z) ↔
      ∃ R : ℝ, ∀ z : ℂ, R ≤ z.re → p z := by
  rw [rightHalf, Filter.eventually_comap, Filter.eventually_atTop]
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R, ?_⟩
    intro z hz
    exact hR z.re hz rfl
  · rintro ⟨R, hR⟩
    refine ⟨R, ?_⟩
    intro r hr z hz
    exact hR z (hr.trans_eq hz.symm)

/-- The right-half-plane filter eventually lies in every fixed open
right half-plane, including the FDSP₂ common branch domain. -/
theorem branchDomain_eventually_rightHalf (rho : ℝ) :
    ∀ᶠ z in rightHalf, z ∈ branchDomain rho := by
  obtain ⟨R, hR⟩ :=
    (Filter.eventually_atTop.mpr
      ⟨2 - rho * Real.log rho, fun r hr => ?_⟩)
  · exact (Filter.eventually_comap.mpr hR)
  · change 1 < r + rho * Real.log rho
    linarith

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

end
