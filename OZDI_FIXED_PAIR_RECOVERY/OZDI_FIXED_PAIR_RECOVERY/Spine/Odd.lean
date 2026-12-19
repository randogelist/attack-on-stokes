import OZDI_FIXED_PAIR_RECOVERY.Spine.Sample

/-! At the odd samples the cleared identity kills the positive product
directly. No division at the zeros of cosine occurs. -/

open Filter

namespace OZDI.FixedPair

theorem odd_samples_zero (σ : ℂ ≃+* ℂ) (L R : ℕ → ℂ)
    (h : ∀ᶠ m : ℕ in atTop,
      L m * Complex.cos (((m : ℂ) + 1 / 2) * σ (Real.pi : ℂ)) =
        R m * Complex.sin (((m : ℂ) + 1 / 2) * σ (Real.pi : ℂ)))
    (hθ : σ ((Real.pi : ℂ) ^ 2) = (Real.pi : ℂ) ^ 2) :
    ∀ᶠ m : ℕ in atTop, R m = 0 := by
  rw [map_pow] at hθ
  have hf : (σ (Real.pi : ℂ) - (Real.pi : ℂ)) *
      (σ (Real.pi : ℂ) + (Real.pi : ℂ)) = 0 := by
    calc
      _ = σ (Real.pi : ℂ) ^ 2 - (Real.pi : ℂ) ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hθ
  filter_upwards [h] with m hm
  have hc : Complex.cos (((m : ℂ) + 1 / 2) * (Real.pi : ℂ)) = 0 := by
    rw [show ((m : ℂ) + 1 / 2) * (Real.pi : ℂ) =
        (m : ℂ) * (Real.pi : ℂ) + (Real.pi : ℂ) / 2 by ring,
      Complex.cos_add_pi_div_two, Complex.sin_nat_mul_pi, neg_zero]
  have hz : Complex.cos (((m : ℂ) + 1 / 2) * σ (Real.pi : ℂ)) = 0 := by
    rcases mul_eq_zero.mp hf with hpos | hneg
    · rw [sub_eq_zero.mp hpos, hc]
    · rw [eq_neg_of_add_eq_zero_left hneg, mul_neg, Complex.cos_neg, hc]
  have hs : Complex.sin (((m : ℂ) + 1 / 2) * σ (Real.pi : ℂ)) ≠ 0 := by
    intro he
    have ht := Complex.sin_sq_add_cos_sq (((m : ℂ) + 1 / 2) * σ (Real.pi : ℂ))
    rw [he, hz] at ht
    norm_num at ht
  rw [hz, mul_zero] at hm
  exact (mul_eq_zero.mp hm.symm).resolve_right hs

end OZDI.FixedPair
