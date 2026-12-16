import CX_01_OZDI.Spine.RR03_Admission
noncomputable section
namespace CX01OZDI

-- R50 candidate: isolate the imaginary part of the existing boundary estimate.
theorem rr_coefficient_zero_of_imaginary (p : Poly) (n : ℕ)
    (hr : (coefficient p n).im = 0)
    (hi : ∀ z : ℂ, 0 < z.im → (PFunctional p z).im = 0) :
    coefficient p n = 0 := by
  let M : ℝ := ((n : ℝ) + 2) * (∑' j : ℕ, ‖coefficient p j‖)
  have hM : 0 ≤ M := mul_nonneg (by positivity) (tsum_nonneg fun _ => norm_nonneg _)
  have hzero : |((n : ℝ) + 1)^2 * (coefficient p n).re| = 0 := by
    apply linear_recovery _ M (abs_nonneg _) hM
    intro y hy
    let z : ℂ := ((n : ℂ) + 1)^2 + (y : ℂ) * Complex.I
    have hz : 0 < z.im := by
      simpa [z, pow_two, Complex.add_im, Complex.mul_im] using hy
    have he := boundary_estimate_derived summability_derived p n y hy
    have him := Complex.abs_im_le_norm ((y : ℂ) * PFunctional p z -
      Complex.I * ((n : ℂ) + 1)^2 * coefficient p n)
    have heq : ((y : ℂ) * PFunctional p z -
      Complex.I * ((n : ℂ) + 1)^2 * coefficient p n).im =
      -(((n : ℝ) + 1)^2 * (coefficient p n).re) := by
      simp [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.add_re,
        Complex.add_im, pow_two, hi z hz] <;> ring
    rw [heq, abs_neg] at him
    exact him.trans (by simpa [z, M, mul_assoc] using he)
  have hre : (coefficient p n).re = 0 := by
    have hh := abs_eq_zero.mp hzero
    exact (mul_eq_zero.mp hh).resolve_left (by positivity)
  apply Complex.ext <;> simp [hre, hr]

-- Explicit native realness and dual-modulus adapters, pending source reconciliation.
def RRRealCoefficients : Prop := ∀ p : Poly, ∀ n : ℕ, (coefficient p n).im = 0

def RRMinimalImaginary : Prop := ∀ p : Poly, RRMinimal p →
  ∀ z : ℂ, 0 < z.im → (PFunctional p z).im = 0

theorem rr_imaginary_iff_ozdi (hr : RRRealCoefficients) :
    RRMinimalImaginary ↔ OZDI.Statement := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨p, hp⟩ := rr_minimal_exists hn
    obtain ⟨n, hne⟩ := rr_minimal_coefficient p hp
    exact hne (rr_coefficient_zero_of_imaginary p n (hr p n) (h p hp))
  · intro h p hp
    exact False.elim (hp.1 (relation_zero_of_ozdi h p hp.2.1))
end CX01OZDI
