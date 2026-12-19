import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSelection

/-!
# Applying the logarithmic density results to the choice of cutoffs

The rank or projection input supplies the set of prefix lengths.
The signed inequality on this set remains an explicit hypothesis.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter OZDIAsym.LogarithmicDensity Anchored

def TestsOn (P : ℕ → Prop) (R : ℕ → ℝ → Prop) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ M : ℕ in atTop, P M → R M (C * (M:ℝ)^t)

theorem tests_on_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {P : ℕ → Prop} (hp : 0 < logLower P) :
    TestsOn P (AnchorTest χ) ↔ CrossBound χ := by
  refine ⟨fun h => cross_of_frequent_anchors χ (frequent_of_logLower hp h), ?_⟩
  intro h t ht
  obtain ⟨C,hC,hc⟩ := cross_all_anchors χ h t ht
  exact ⟨C,hC,Eventually.of_forall fun M _ =>
    ⟨_, selects_square M, hc M _ (selects_square M)⟩⟩

theorem primitive_grh_on {P : ℕ → Prop} (hp : 0 < logLower P)
    (h : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → TestsOn P (AnchorTest χ)) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → ∀ s : ℂ, 0 < s.re → s.re < 1 →
        χ.LFunction s = 0 → s.re = (1:ℝ)/2 :=
  primitive_grh_of_cross fun N _ χ hp' => (tests_on_iff χ hp).mp (h N χ hp')

theorem primitive_grh_half_local {J : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hproj : ∀ᶠ n : ℕ in atTop, halfSites J n →
      1 - ((OZDIAsym.NumericalDensity.sites n).card : ℝ) / n ≤
        J n / ((n : ℝ) * Real.log n) + projectionError n)
    (hfreq : ρ ≤ logLower (halfSites J))
    (h : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → TestsOn good (AnchorTest χ)) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → ∀ s : ℂ, 0 < s.re → s.re < 1 →
        χ.LFunction s = 0 → s.re = (1:ℝ)/2 :=
  primitive_grh_on ((half_pos hρ).trans_le
    (OZDI_LOGARITHMIC_DENSITY_half_local hproj hfreq)) h

/-- A simultaneous test for one prescribed irrationality and one
character. The density clause prevents vacuous success on an empty set. -/
theorem power_and_cross_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (k : ℕ) (r s : ℕ → ℚ) (hrs : ∀ i, k < i → r i ≠ s i)
    (hg : 0 < logLower good) :
    (OutsideQ (Z k) ∧ CrossBound χ) ↔
      (0 < logLower (powerSuccess k r s) ∧
        TestsOn (powerSuccess k r s) (AnchorTest χ)) := by
  constructor
  · rintro ⟨hk, hc⟩
    have hp := hg.trans_le (logLower_good_le_powerSuccess hrs hk)
    exact ⟨hp,(tests_on_iff χ hp).mpr hc⟩
  · rintro ⟨hp, ht⟩
    obtain ⟨n,hn⟩ := exists_of_pos_logLower hp
    exact ⟨outside_of_powerSuccess hrs hn, (tests_on_iff χ hp).mp ht⟩

#print axioms tests_on_iff
#print axioms primitive_grh_half_local
#print axioms power_and_cross_iff

end Secondgen.Admission.OddURH

end
