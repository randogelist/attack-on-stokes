import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Reflection

/-!
# WX-05. Cancel equal analytic orders on the boundary

The filled quotient is determined by its punctured values. Ordinary
division in the field would give zero at a common zero.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter
open scoped Topology

def fillQuotient (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  limUnder (𝓝[≠] z) (f / g)

theorem fill_germ {f g u : ℂ → ℂ} {a : ℂ} (hu : AnalyticAt ℂ u a)
    (he : f / g =ᶠ[𝓝[≠] a] u) : fillQuotient f g =ᶠ[𝓝 a] u := by
  have hh : ∀ᶠ z in 𝓝 a, z ≠ a → (f / g) z = u z :=
    eventually_nhdsWithin_iff.mp he
  filter_upwards [hh.eventually_nhds, hu.eventually_continuousAt] with z hz hcz
  have h : f / g =ᶠ[𝓝[≠] z] u := by
    by_cases hza : z = a
    · subst z
      exact he
    · apply Eventually.filter_mono nhdsWithin_le_nhds
      filter_upwards [hz, eventually_ne_nhds hza] with w hw hwa
      exact hw hwa
  have ht : Tendsto u (𝓝[≠] z) (𝓝 (u z)) := hcz.continuousWithinAt
  exact (ht.congr' h.symm).limUnder_eq

theorem fill_regular {f g : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) (hne : g a ≠ 0) :
    AnalyticAt ℂ (fillQuotient f g) a ∧ fillQuotient f g a = f a / g a := by
  have h := hf.div hg hne
  have he := fill_germ (f := f) (g := g) h (EventuallyEq.refl _ _)
  exact ⟨h.congr he.symm, he.eq_of_nhds⟩

theorem fill_equal_order {f g : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (ho : analyticOrderAt f a = analyticOrderAt g a) (ht : analyticOrderAt g a ≠ ⊤) :
    AnalyticAt ℂ (fillQuotient f g) a ∧ fillQuotient f g a ≠ 0 := by
  let n := analyticOrderNatAt g a
  have hn : analyticOrderAt g a = n := (Nat.cast_analyticOrderNatAt ht).symm
  obtain ⟨u, hu, hnu, heu⟩ := hf.analyticOrderAt_eq_natCast.mp (ho.trans hn)
  obtain ⟨v, hv, hnv, hev⟩ := hg.analyticOrderAt_eq_natCast.mp hn
  simp only [smul_eq_mul] at heu hev
  have ha := hu.div hv hnv
  have he : fillQuotient f g =ᶠ[𝓝 a] u / v := by
    apply fill_germ ha
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [heu, hev] with z hz hw hza
    rw [Pi.div_apply, Pi.div_apply, hz, hw]
    exact mul_div_mul_left _ _ (pow_ne_zero n (sub_ne_zero.mpr hza))
  refine ⟨ha.congr he.symm, ?_⟩
  rw [he.eq_of_nhds, Pi.div_apply]
  exact div_ne_zero hnu hnv

end Secondgen.Admission.OddURH.WX05

end
