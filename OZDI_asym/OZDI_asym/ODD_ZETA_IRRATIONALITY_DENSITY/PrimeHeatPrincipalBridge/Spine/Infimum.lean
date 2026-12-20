import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.UniformEnergy
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! The infimum is taken over actual sums of nonnegative energies.
It is defined and lies in [0,1] independently of the finite model. -/
set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

open OverflowResidueRH

def energies : Set ℝ := {E | ∃ (d : ℕ) (q : Fin d → ℝ), Residual q E}

/-- Squared distance of the constant function from polynomial multiples. -/
def hardyDefect : ℝ := sInf energies

theorem residual_zero : Residual (0 : Fin 1 → ℝ) 1 := by
  have he : HasSum (fun _ : ℕ => ‖(0 : ℂ)‖^2) (0 : ℝ) := by
    simpa using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
  have hv (s : ℂ) (_hs : 1/2 < s.re) :
      HasSum (fun n : ℕ => (0:ℂ) * ((s-1)/s)^n)
        (polynomial (0 : Fin 1 → ℝ) ((s-1)/s) * profile s) := by
    simpa [polynomial] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
  simpa using residual_of_product Nat.one_pos (0 : Fin 1 → ℝ)
    (c := fun _ => 0) (by simp) he hv

theorem energies_nonempty : energies.Nonempty := ⟨1, 1, 0, residual_zero⟩

theorem energies_nonneg {E : ℝ} (h : E ∈ energies) : 0 ≤ E := by
  obtain ⟨d, q, hq⟩ := h
  exact hq.nonneg

theorem energies_bddBelow : BddBelow energies :=
  ⟨0, fun _ h => energies_nonneg h⟩

theorem Residual.defect_le {d : ℕ} {q : Fin d → ℝ} {E : ℝ}
    (h : Residual q E) : hardyDefect ≤ E :=
  csInf_le energies_bddBelow (show E ∈ energies from ⟨d, q, h⟩)

theorem hardyDefect_nonneg : 0 ≤ hardyDefect :=
  le_csInf energies_nonempty (fun _ h => energies_nonneg h)

theorem hardyDefect_le_one : hardyDefect ≤ 1 := residual_zero.defect_le

theorem exists_residual_lt {b : ℝ} (hb : hardyDefect < b) :
    ∃ (d : ℕ) (q : Fin d → ℝ) (E : ℝ), Residual q E ∧ E < b := by
  obtain ⟨e, he, hlt⟩ := exists_lt_of_csInf_lt energies_nonempty hb
  obtain ⟨d, q, hq⟩ := he
  exact ⟨d, q, e, hq, hlt⟩

theorem smallHardy_iff_defect_zero : SmallHardy ↔ hardyDefect = 0 := by
  constructor
  · intro h
    refine le_antisymm ?_ hardyDefect_nonneg
    apply le_of_not_gt
    intro hpos
    obtain ⟨n, x, e, he, hlt⟩ := h hardyDefect hpos
    exact (not_lt_of_ge he.defect_le) hlt
  · intro he ε hε
    exact exists_residual_lt (he.trans_lt hε)

theorem smallPrefixes_iff_defect_zero : SmallPrefixes ↔ hardyDefect = 0 :=
  smallPrefixes_iff_smallHardy.trans smallHardy_iff_defect_zero

/-- At one right-hand zero, every trial energy has this same lower bound.
Taking the infimum does not require the existence of an optimizer. -/
theorem hardyDefect_obstruction {s : ℂ} (hs : 1/2 < s.re)
    (hz : entireRiemannXi s = 0) :
    2*s.re - 1 ≤ hardyDefect * (s.re^2 + s.im^2) := by
  have hp : 0 < s.re^2 + s.im^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (sq_nonneg _)
  apply (div_le_iff₀ hp).mp
  refine le_csInf energies_nonempty ?_
  rintro E ⟨n, q, hq⟩
  exact (div_le_iff₀ hp).mpr (residual_obstruction hq hs hz)

end PrimeRadialHeatIsometry.PrincipalBridge

end
