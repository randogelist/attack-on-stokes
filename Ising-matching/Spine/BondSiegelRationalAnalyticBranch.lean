import Spine.BondSiegelAnchorAdmission

namespace IsingMatching

theorem BOND_RATIONAL_ANALYTIC_BRANCH
    (F Psi : ℂ → ℂ) (v : ℝ) (rho delta : ℝ)
    (hrho : 0 < rho) (hd : 0 < delta)
    (hz : F (v : ℂ) = 0)
    (hc : ContinuousAt (fun x : ℝ => F (x : ℂ)) v)
    (hl : ∀ x : ℝ, |x-v| < delta → Psi (F (x : ℂ)) = (x : ℂ))
    (hr : ∀ w : ℂ, ‖w‖ < rho → F (Psi w) = w)
    (ha : ∀ w : ℂ, ‖w‖ < rho → AnalyticAt ℂ Psi w) :
    ∃ (u : ℚ) (Phi : ℂ → ℂ),
      Phi 0 = (u : ℂ) ∧ Phi 1 = (v : ℂ) ∧
      (∀ z : ℂ, ‖z‖ < 2 → F (Phi z) = (1-z)*F (u : ℂ)) ∧
      (∀ z : ℂ, ‖z‖ < 2 → AnalyticAt ℂ Phi z) := by
  obtain ⟨u, hs, hu⟩ :=
    BOND_RATIONAL_ANCHOR_ADMISSION F Psi v rho delta hrho hd hz hc hl
  have hv : Psi 0 = (v : ℂ) := by
    have h := hl v (by simpa using hd)
    simpa [hz] using h
  obtain ⟨Phi, hPhi⟩ :=
    BOND_ANALYTIC_HOMOTOPY_ASSEMBLY F Psi (u : ℂ) (v : ℂ) rho hs hr ha hu hv
  exact ⟨u, Phi, hPhi⟩

end IsingMatching
