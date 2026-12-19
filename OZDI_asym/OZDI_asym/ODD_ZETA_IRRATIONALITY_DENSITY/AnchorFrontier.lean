import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.TailRigidity

/-!
# The boundary between the two binomial systems

At unit scale alone, the first odd row bounds every coordinate. Together
with the eventual even equation, this suffices for exact identification.
Even both odd scales together allow a rational site among transcendental
neighbors if one drops the eventual even equation.
-/

noncomputable section

namespace Secondgen.Admission.Anchored

open Filter OZDIAsym.OddDensity

theorem frequent_even_failure {y : ℕ → ℝ} (ho : UnitRows y)
    (hne : y ≠ centered) : ∃ᶠ j in atTop, y j ≠ forcing j + P y j := by
  intro h
  apply hne
  apply unit_eventual_unique ho
  filter_upwards [h] with j hj
  exact not_not.mp hj

/-- This conclusion refers to comparison sequences, not zeta values. -/
theorem rational_site_models (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ y : ℕ → ℝ, OddRows y ∧
      (∀ j, 0 < y j ∧ |y j - centered j| < ε * centered j) ∧
      (∃ q : ℚ, 1 + y k = (q : ℝ)) ∧
      (∀ j, j ≠ k → Transcendental ℚ (1 + y j)) ∧
      (CX_BR → InfiniteRank y) ∧
      ∃ᶠ j in atTop, y j ≠ forcing j + P y j := by
  obtain ⟨y, ho, hp, hq, hk, ht, hr⟩ := flexible_odd_rows k he
  exact ⟨y, ho, hp, hq, ht, hr, frequent_even_failure
    (fun m => (ho m).2) (fun h => hk.ne (congrFun h k).symm)⟩

#print axioms rational_site_models
#print axioms unit_eventual_unique
#print axioms fixed_iff_no_rational_model
#print axioms fixed_iff_two_omissions
#print axioms outside_of_tailTest
#print axioms iterate_not_trace
#print axioms fixed_iff_power_logLower_half_local
#print axioms all_outsideQ_iff_finite_atomTwo_rank

end Secondgen.Admission.Anchored

end
