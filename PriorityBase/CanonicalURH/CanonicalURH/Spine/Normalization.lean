import CanonicalURH.Spine.Covariance

/-! The completed twist in BX08 can include a nonvanishing analytic
factor. Translation up to this factor already suffices for projection.
No sector law for the dual and no critical-line seed are needed. -/
set_option autoImplicit false
noncomputable section
namespace CanonicalURH.Registry

variable {D : Type*} (R : Registry D)

def UnitTranslations : Prop :=
  ∀ d : D, R.sector d = .cusp → ∀ u : ℂ, u.re = 0 →
    ∃ d' : D, R.sector d' = .cusp ∧
      ∃ q : ℂ → ℂ, (∀ s, AnalyticAt ℂ q s) ∧ (∀ s, q s ≠ 0) ∧
        ∃ a : ℝ, ∀ s : ℂ, a < s.re → R.germ d' s = q s * R.germ d (s+u)

theorem exact_to_unit (laws : R.CuspLaws) : R.UnitTranslations := by
  intro d hd u hu
  obtain ⟨e,he,a,ha⟩ := laws.translate d hd u hu
  refine ⟨e,he,fun _ => 1,fun _ => analyticAt_const,fun _ => one_ne_zero,a,?_⟩
  intro s hs
  rw [ha s hs, one_mul]

theorem translated_unit (c : R.ClassicalTotal) (laws : R.UnitTranslations)
    {z w : ℂ} (hz : z ∈ R.zeros .cusp) (he : z.re = w.re) :
    w ∈ R.zeros .cusp := by
  obtain ⟨j,hj,hz⟩ := (R.zero_iff .cusp z).mp hz
  obtain ⟨hs,ho⟩ := (R.mark_iff j z).mp hz
  let u := z-w
  have hu : u.re = 0 := by simp [u,he]
  obtain ⟨d,hd,q,hq,hn,a,ha⟩ := laws j.val.1 hj u hu
  obtain ⟨b,hb⟩ := j.property.1.2.2
  have hc : R.Continues d (q * (j.val.2 ∘ (· + u))) := by
    refine ⟨?_,?_,max a b,?_⟩
    · intro s _
      exact (hq s).meromorphicAt.mul
        (meromorphicAt_comp_add_const_iff_meromorphicAt.mpr
          (j.property.1.1 _ (Set.mem_univ _)))
    · intro s
      rw [meromorphicOrderAt_mul_of_ne_zero (hq s) (hn s),
        meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt]
      exact j.property.1.2.1 _
    · intro s h
      have hsu : b < (s+u).re := by
        rw [Complex.add_re,hu,add_zero]
        exact (le_max_right a b).trans_lt h
      rw [Pi.mul_apply, Function.comp_apply, ha s ((le_max_left a b).trans_lt h),
        hb (s+u) hsu]
  refine R.continue_mark c hd hc (z := w) (by rwa [← he]) ?_
  rwa [meromorphicOrderAt_mul_of_ne_zero (hq w) (hn w),
    meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt,
    show w + u = z by unfold u; ring]

theorem project_unit (c : R.ClassicalTotal) (laws : R.UnitTranslations) :
    ∀ z ∈ R.zeros .cusp, (z.re : ℂ) ∈ R.zeros .cusp :=
  fun _ hz => R.translated_unit c laws hz rfl

end CanonicalURH.Registry
end
