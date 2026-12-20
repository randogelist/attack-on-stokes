import FRONTIER_PRIME.SplittingCriterion.Generators
import FRONTIER_PRIME.SplittingCriterion.RootPairs

/-! A rational automorphism of the base field is determined by the image
of a single radical and a primitive m-th root of unity. -/

namespace FrontierPrime.SC
open NumberField
set_option autoImplicit false

theorem upper_from_radical {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] {m : ℕ} [Polynomial.IsSplittingField ℚ K (kummerPolynomial m 1)]
    (hm : 0 < m) (a g : K) (ha : a ^ m = 2) (hg : IsPrimitiveRoot g m) :
    Module.finrank ℚ K ≤ m * m.totient := by
  letI : NeZero m := ⟨hm.ne'⟩
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, zero_pow hm.ne'] at ha
    exact (two_ne_zero : (2 : K) ≠ 0) ha.symm
  rw [← IsGalois.card_aut_eq_finrank]
  refine card_of_root_pairs hm a g ha hg ?_
  intro σ τ h₁ h₂
  refine automorphism_ext (m := m) (n := 1) hm (by decide) σ τ ?_ ?_
  · intro b hb
    have hb' : (b : K) ^ m = 2 := by
      simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hb
    have hr : ((b : K) / a) ^ m = 1 := by
      rw [div_pow, hb', ha, div_self (two_ne_zero : (2 : K) ≠ 0)]
    obtain ⟨j,_,hj⟩ := hg.eq_pow_of_pow_eq_one hr
    have he : g ^ j * a = (b : K) := (eq_div_iff ha0).mp hj
    rw [← he, map_mul, map_mul, map_pow, map_pow, h₁, h₂]
  · intro b hb
    rw [pow_one] at hb
    rw [hb]
    change σ (1 : K) = τ (1 : K)
    rw [map_one, map_one]

end FrontierPrime.SC
