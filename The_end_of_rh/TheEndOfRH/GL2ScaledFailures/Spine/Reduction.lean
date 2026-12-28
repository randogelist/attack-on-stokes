import TheEndOfRH.GL2ScaledFailures.Spine.Window
import TheEndOfRH.GL2ScaledFailures.Spine.Roots

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled

open Filter GrandRHGL12.Arithmetic R07GL2.GoodGrid R07GL2.GoodEuler R07GL2.LitSym
open scoped NumberField ENNReal Topology Classical

universe u
variable {K : Type u} [Field K] [NumberField K]

variable {D : Parameters K} {F : CuspEigen K}

/-- The proof uses the linear factors in RieszIdentity. Mere continuity
of the comparison unit would not supply a linear estimate at its zeros. -/
theorem dichotomy (h : RieszIdentity D F) :
    (∀ᶠ n in atTop, PolynomialPass F n) ∨
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c * scale n ≤ ((failures (stage F) n).card : ℝ)) := by
  by_cases hn : ∀ t ∈ Set.Icc (0 : ℝ) (1/4), h.comparison.unitPart t ≠ 0
  · left
    obtain ⟨c,hc,hlow⟩ := lower_of_unit h.comparison.continuous hn h.comparison.factorization
    have hpoly := eventually_polynomial h.comparison.order_lt hc
      (approximation h.comparison.expansions) hlow
    filter_upwards [eventually_ge_atTop 4, hpoly] with n hn₄ hpass
    exact ⟨hn₄, hpass⟩
  · right
    obtain ⟨t, hbad⟩ := not_forall.mp hn
    obtain ⟨ht, ht'⟩ := not_forall.mp hbad
    have ht0 : h.comparison.unitPart t = 0 := Classical.byContradiction ht'
    have hp : 0 < t := ht.1.lt_of_ne (by
      intro he
      rw [← he] at ht0
      exact h.comparison.origin ht0)
    have he : leading (reflected D F h.regular) t = 0 := by
      change leading h.comparison.value t = 0
      rw [h.comparison.factorization t ht, ht0, mul_zero]
    obtain ⟨L,hL,hb⟩ := root_bound h.regular hp ht.2 he
    exact many_of_root h.row.expansions hp ht.2 hL hb

theorem polynomial_of_zero (h : RieszIdentity D F) (hz : ZeroLiminf F) :
    ∀ᶠ n in atTop, PolynomialPass F n := by
  rcases dichotomy h with ok | ⟨c,hc,hm⟩
  · exact ok
  · exact (not_zero_of_many hc hm hz).elim

theorem cofinal_iff_zero (h : RieszIdentity D F) :
    Cofinal (stage F) ↔ ZeroLiminf F := by
  refine ⟨zero_of_cofinal, ?_⟩
  intro hz M
  obtain ⟨n,hn,hp⟩ := ((eventually_ge_atTop M).and (polynomial_of_zero h hz)).exists
  exact ⟨n,hn,hp.pass⟩

end R07GL2.Scaled
end
