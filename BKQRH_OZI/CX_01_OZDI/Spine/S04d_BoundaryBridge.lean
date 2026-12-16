import CX_01_OZDI.Spine.S04_MomentRecovery
import CX_01_OZDI.Spine.S04c_KernelAssembly

noncomputable section
namespace CX01OZDI

-- R14 candidate: exact pointwise identification, with nonzero denominators.
theorem scaled_functional_term (p : Poly) (N n : ℕ) (y : ℝ)
    (hy : 0 < y) :
    (y : ℂ) * (coefficient p n /
      (1 - ((((N : ℂ) + 1)^2) + (y : ℂ) * Complex.I) /
        (((n : ℂ) + 1)^2))) = boundaryKernel (coefficient p) N y n := by
  have hn : (n : ℂ) + 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hd : (((n : ℂ) + 1)^2) - (((N : ℂ) + 1)^2) - (y : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [pow_two, Complex.sub_im, Complex.add_im, Complex.mul_im] at hi
    linarith
  unfold boundaryKernel
  push_cast
  have he : 1 - ((((N : ℂ) + 1)^2) + (y : ℂ) * Complex.I) / (((n : ℂ) + 1)^2) ≠ 0 := by
    intro h
    apply hd
    have h' := (sub_eq_zero.mp h).symm
    have hh := (div_eq_iff (pow_ne_zero 2 hn)).mp h'
    linear_combination -hh
  have hden : 1 - ((((N : ℂ) + 1)^2) + (y : ℂ) * Complex.I) / (((n : ℂ) + 1)^2) =
      ((((n : ℂ) + 1)^2) - (((N : ℂ) + 1)^2) - (y : ℂ) * Complex.I) / (((n : ℂ) + 1)^2) := by
    field_simp [hn] <;> ring
  rw [hden, div_div_eq_mul_div]
  have hd' : ((n : ℂ) + 1)^2 - (((N : ℂ) + 1)^2) - (y : ℂ) * Complex.I =
      ((n : ℂ) + 1)^2 - ((N : ℂ) + 1)^2 - (y : ℂ) * Complex.I := rfl
  rw [mul_div_assoc]
  congr 1 <;> ring

theorem scaled_functional_tsum (p : Poly) (N : ℕ) (y : ℝ) (hy : 0 < y) :
    (y : ℂ) * PFunctional p ((((N : ℂ) + 1)^2) + (y : ℂ) * Complex.I) =
      ∑' n, boundaryKernel (coefficient p) N y n := by
  unfold PFunctional
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  exact scaled_functional_term p N n y hy

theorem boundary_estimate_derived : BoundaryEstimateBridge := by
  intro hs p N y hy
  rw [scaled_functional_tsum p N y hy]
  simpa only [Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast] using
    boundaryKernel_tsum_estimate_of_summable (coefficient p) N y hy (hs p)

end CX01OZDI
