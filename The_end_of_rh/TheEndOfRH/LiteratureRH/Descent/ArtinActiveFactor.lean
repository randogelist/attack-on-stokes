import TheEndOfRH.LiteratureRH.Descent.ArtinDedekindPreLean

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ArtinActiveFactor
open Filter ProviderRH08Dirichlet ArtinDedekindPreLean

/-- Only an eventual real identity is needed. No continuation of the factors is used. -/
theorem active {n : ℕ} (D : Label) (a : Fin n → ℤ) (f : Fin n → ℝ → ℂ)
    (h : ∀ᶠ x : ℝ in atTop, value D x = ∏ i, f i x ^ (a i)) :
    ∃ i, a i ≠ 0 ∧ ∀ R : ℝ, ∃ x : ℝ, R < x ∧ f i x ≠ 1 := by
  letI := D.positive
  by_contra! hnone
  have he : ∀ᶠ x : ℝ in atTop, ∀ i, f i x ^ (a i) = 1 := by
    refine eventually_all.mpr ?_
    intro i
    by_cases hz : a i = 0
    · exact Eventually.of_forall fun x => by rw [hz, zpow_zero]
    obtain ⟨R, hR⟩ := hnone i hz
    filter_upwards [eventually_gt_atTop R] with x hx
    rw [hR x hx, one_zpow]
  obtain ⟨R, hR⟩ := eventually_atTop.1 (h.and he)
  obtain ⟨x, hx, hn⟩ := ArtinVariation.variesAbove D.χ R
  obtain ⟨hv, hp⟩ := hR x (le_trans (le_max_right _ _) hx.le)
  exact hn (hv.trans (Finset.prod_eq_one fun i _ => hp i))

theorem represented {H : StripLFamily} {B : NativeArtinMeromorphicFamily}
    (E : ProviderRH07Euler.Euler H B) (T : Tail B) :
    ∃ i : Fin (E.count T.b), E.exponent T.b i ≠ 0 ∧
      ∀ R : ℝ, ∃ x : ℝ, R < x ∧ H.value (E.factors T.b i) x ≠ 1 := by
  apply active T.D (E.exponent T.b) (fun i x => H.value (E.factors T.b i) x)
  filter_upwards [eventually_gt_atTop T.cutoff, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have h := (T.agrees x hx).symm.trans (E.agreement T.b (x : ℂ) (by simpa using hx1))
  rw [Finset.prod_apply] at h
  exact h

#print axioms active
#print axioms represented
end TheEndOfRH.LiteratureRH.Descent.ArtinActiveFactor
