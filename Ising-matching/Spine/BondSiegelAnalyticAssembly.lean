import Spine.BondSiegelAnalyticTransport

namespace IsingMatching

/-- Assemble the disk-wide analytic homotopy from one local analytic inverse.
The local inverse and anchor conditions remain explicit. -/
theorem BOND_ANALYTIC_HOMOTOPY_ASSEMBLY
    (F Psi : ℂ → ℂ) (u v : ℂ) (rho : ℝ)
    (hc : 3 * ‖F u‖ < rho)
    (hinv : ∀ w : ℂ, ‖w‖ < rho → F (Psi w) = w)
    (ha : ∀ w : ℂ, ‖w‖ < rho → AnalyticAt ℂ Psi w)
    (hanchor : Psi (F u) = u) (hroot : Psi 0 = v) :
    ∃ Phi : ℂ → ℂ, Phi 0 = u ∧ Phi 1 = v ∧
      (∀ z : ℂ, ‖z‖ < 2 → F (Phi z) = (1-z)*F u) ∧
      (∀ z : ℂ, ‖z‖ < 2 → AnalyticAt ℂ Phi z) := by
  refine ⟨fun z => Psi ((1-z)*F u), ?_, ?_, ?_, ?_⟩
  · simpa using hanchor
  · simpa using hroot
  · intro z hz
    exact hinv _ (BOND_HOMOTOPY_DISK (F u) z rho hc hz)
  · intro z hz
    exact BOND_COMPLEX_HOMOTOPY_ANALYTIC F Psi u rho hc ha z hz

end IsingMatching
