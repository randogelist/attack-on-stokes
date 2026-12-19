import OZDI_FIXED_PAIR_RECOVERY.Spine.Theta

/-! Extract the phase limit from the cleared reflection identity and
recover the vanishing samples once the square of pi is fixed. -/

noncomputable section

open Filter
open scoped Topology

namespace OZDI.FixedPair

def SampleIdentity (σ : ℂ ≃+* ℂ) (L R : ℕ → ℂ) : Prop :=
  ∀ᶠ m : ℕ in atTop, L m * Complex.cos ((m : ℂ) * σ (Real.pi : ℂ)) =
    R m * Complex.sin ((m : ℂ) * σ (Real.pi : ℂ))

private theorem sample_cos_ne_zero {z : ℂ} (hs : Complex.sin z = 0) :
    Complex.cos z ≠ 0 := by
  intro hc
  have h := Complex.sin_sq_add_cos_sq z
  simp [hs, hc] at h

theorem tangentLimit_of_samples (σ : ℂ ≃+* ℂ) (L R : ℕ → ℂ)
    (h : SampleIdentity σ L R) (hR : ∀ᶠ m : ℕ in atTop, R m ≠ 0)
    (hlim : Tendsto (fun m => L m / R m) atTop (𝓝 0)) :
    TangentLimit σ := by
  unfold SampleIdentity at h
  have hc : ∀ᶠ m : ℕ in atTop, Complex.cos ((m : ℂ) * σ (Real.pi : ℂ)) ≠ 0 := by
    filter_upwards [h, hR] with m hm hr
    intro hz
    rw [hz, mul_zero] at hm
    exact sample_cos_ne_zero ((mul_eq_zero.mp hm.symm).resolve_left hr) hz
  refine ⟨hc, hlim.congr' ?_⟩
  filter_upwards [h, hR, hc] with m hm hr hz
  change L m / R m = Complex.tan ((m : ℂ) * σ (Real.pi : ℂ))
  rw [Complex.tan_eq_sin_div_cos, div_eq_div_iff hr hz, hm, mul_comm (R m)]

theorem samples_zero_of_theta_fixed (σ : ℂ ≃+* ℂ) (L R : ℕ → ℂ)
    (h : SampleIdentity σ L R) (hθ : σ ((Real.pi : ℂ) ^ 2) = (Real.pi : ℂ) ^ 2) :
    ∀ᶠ m : ℕ in atTop, L m = 0 := by
  have hs (m : ℕ) : Complex.sin ((m : ℂ) * σ (Real.pi : ℂ)) = 0 := by
    rw [map_pow] at hθ
    have hf : (σ (Real.pi : ℂ) - (Real.pi : ℂ)) *
        (σ (Real.pi : ℂ) + (Real.pi : ℂ)) = 0 := by
      calc
        _ = σ (Real.pi : ℂ) ^ 2 - (Real.pi : ℂ) ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr hθ
    rcases mul_eq_zero.mp hf with hpos | hneg
    · rw [sub_eq_zero.mp hpos, Complex.sin_nat_mul_pi]
    · rw [eq_neg_of_add_eq_zero_left hneg, mul_neg, Complex.sin_neg,
        Complex.sin_nat_mul_pi, neg_zero]
  unfold SampleIdentity at h
  filter_upwards [h] with m hm
  rw [hs m, mul_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_right (sample_cos_ne_zero (hs m))

end OZDI.FixedPair
