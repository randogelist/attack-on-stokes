import Spine.BondSiegelRationalAnchor

namespace IsingMatching

theorem BOND_RATIONAL_ANCHOR_ADMISSION
    (F Psi : ℂ → ℂ) (v : ℝ) (rho delta : ℝ)
    (hrho : 0 < rho) (hd : 0 < delta)
    (hzero : F (v : ℂ) = 0)
    (hc : ContinuousAt (fun x : ℝ => F (x : ℂ)) v)
    (hleft : ∀ x : ℝ, |x-v| < delta →
      Psi (F (x : ℂ)) = (x : ℂ)) :
    ∃ u : ℚ, 3 * ‖F (u : ℂ)‖ < rho ∧
      Psi (F (u : ℂ)) = (u : ℂ) := by
  obtain ⟨u, hlo, hhi, hsmall⟩ :=
    BOND_RATIONAL_ANCHOR F v rho delta hrho hd hzero hc
  refine ⟨u, hsmall, ?_⟩
  have hu : |(u : ℝ)-v| < delta := by
    rw [abs_of_neg (sub_neg.mpr hhi)]
    linarith
  exact_mod_cast hleft (u : ℝ) hu

end IsingMatching
