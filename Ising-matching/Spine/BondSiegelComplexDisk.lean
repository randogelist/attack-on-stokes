import Spine.BondSiegelInverseExistence
import Mathlib.Analysis.Complex.Basic

namespace IsingMatching

/-- A small anchor transports the radius-two disk into the inverse domain. -/
theorem BOND_HOMOTOPY_DISK (c z : ℂ) (rho : ℝ)
    (hc : 3 * ‖c‖ < rho) (hz : ‖z‖ < 2) :
    ‖(1-z)*c‖ < rho := by
  rw [norm_mul]
  have h : ‖(1 : ℂ)-z‖ ≤ 1 + ‖z‖ := by
    simpa using norm_sub_le (1 : ℂ) z
  have h' : ‖(1 : ℂ)-z‖ ≤ 3 := by linarith
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h' (norm_nonneg c)) hc

/-- Transport a local complex inverse without assuming global continuation. -/
theorem BOND_COMPLEX_HOMOTOPY
    (F Psi : ℂ → ℂ) (u v : ℂ) (rho : ℝ)
    (hc : 3 * ‖F u‖ < rho)
    (hinv : ∀ w : ℂ, ‖w‖ < rho → F (Psi w) = w)
    (hanchor : Psi (F u) = u) (hroot : Psi 0 = v) :
    ∃ Phi : ℂ → ℂ, Phi 0 = u ∧ Phi 1 = v ∧
      ∀ z : ℂ, ‖z‖ < 2 → F (Phi z) = (1-z)*F u := by
  refine ⟨fun z => Psi ((1-z)*F u), ?_, ?_, ?_⟩
  · simpa using hanchor
  · simpa using hroot
  · intro z hz
    exact hinv _ (BOND_HOMOTOPY_DISK (F u) z rho hc hz)

end IsingMatching
