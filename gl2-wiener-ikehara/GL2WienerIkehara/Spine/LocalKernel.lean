import KTheta6N.Spine.PNTA_Wiener

/-!
BX04d. Adapted from auto_cheby_exists_smooth_nonneg_fourier_kernel in
KTheta6N.Spine.PNTA_Wiener (mo271/PrimeNumberTheoremAnd, Apache-2.0).
The bump now lives on (0,r). Its convolution with the adjoint has
support inside (−r,r), so only a local pole neighborhood is needed.
-/
set_option autoImplicit false
noncomputable section
namespace GL2WienerIkehara
open Real Complex MeasureTheory FourierTransform
open scoped ContDiff ComplexConjugate Pointwise

theorem small_kernel (r : ℝ) (hr : 0 < r) :
    ∃ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ y, 0 ≤ (𝓕 ψ y).re ∧ (𝓕 ψ y).im = 0) ∧
      0 < (𝓕 ψ 0).re ∧ ∀ t : ℝ, ψ t ≠ 0 → |t| < r := by
  obtain ⟨b, hb, hbc, hlow, _, hsupp⟩ :=
    smooth_urysohn_support_Ioo (a := 0) (b := r / 2) (c := r / 2) (d := r)
      (half_pos hr) (half_lt_self hr)
  let φ : ℝ → ℂ := Complex.ofReal ∘ b
  let φrev : ℝ → ℂ := fun x => conj (φ (-x))
  let ψ : ℝ → ℂ := convolution φ φrev (ContinuousLinearMap.mul ℂ ℂ) volume
  have hφ : ContDiff ℝ ∞ φ := contDiff_ofReal.comp hb
  have hφc : HasCompactSupport φ := hbc.comp_left rfl
  have hv : ContDiff ℝ ∞ φrev := Complex.conjCLE.contDiff.comp (hφ.comp contDiff_neg)
  have hvc : HasCompactSupport φrev :=
    (hφc.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (by simp)
  have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hvi : Integrable φrev := hv.continuous.integrable_of_hasCompactSupport hvc
  have hψ : ContDiff ℝ ∞ ψ := by
    convert! hvc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
      (hφ.continuous.locallyIntegrable (μ := volume)) hv
  have hψc : HasCompactSupport ψ :=
    HasCompactSupport.convolution (ContinuousLinearMap.mul ℂ ℂ) hφc hvc
  have hsq (y : ℝ) : 𝓕 ψ y = (Complex.normSq (𝓕 φ y) : ℂ) := by
    change 𝓕 (convolution φ φrev (ContinuousLinearMap.mul ℂ ℂ) volume) y = _
    rw [Real.fourierIntegral_convolution hφi hvi, Pi.mul_apply]
    change 𝓕 φ y * 𝓕 (fun x => conj (φ (-x))) y = _
    rw [Real.fourierIntegral_conj_neg y, mul_comm, ← Complex.normSq_eq_conj_mul_self]
  refine ⟨ψ, hψ, hψc, ?_, ?_, ?_⟩
  · intro y
    rw [hsq]
    exact ⟨Complex.normSq_nonneg _, rfl⟩
  · have hb0 (x : ℝ) : 0 ≤ b x := by
      have hx := hlow x
      by_cases h : x ∈ Set.Icc (r / 2) (r / 2)
      · simp only [Set.indicator_of_mem h, Pi.one_apply] at hx
        exact zero_le_one.trans hx
      · simp only [Set.indicator_of_notMem h] at hx
        exact hx
    have hvol : 0 < volume (Function.support b) := by
      rw [hsupp, Real.volume_Ioo, sub_zero]
      exact ENNReal.ofReal_pos.mpr hr
    have hbi : Integrable b := hb.continuous.integrable_of_hasCompactSupport hbc
    have hpos : 0 < ∫ x, b x :=
      (integral_pos_iff_support_of_nonneg_ae (.of_forall hb0) hbi).2 hvol
    have hzero : 0 < (𝓕 φ 0).re := by
      simp only [φ, fourier_real_eq, mul_zero, neg_zero, AddChar.map_zero_eq_one,
        one_smul, Function.comp_apply]
      have hint : Integrable (fun x => (b x : ℂ)) := hbi.ofReal
      calc
        (∫ x, (b x : ℂ)).re = ∫ x, (b x : ℂ).re := (integral_re hint).symm
        _ = ∫ x, b x := by simp only [Complex.ofReal_re]
        _ > 0 := hpos
    rw [hsq, Complex.ofReal_re]
    exact Complex.normSq_pos.2 (fun h => hzero.ne' (by simp [h]))
  · intro t ht
    have hsub := support_convolution_subset (f := φ) (g := φrev) (μ := volume)
      (ContinuousLinearMap.mul ℂ ℂ)
    have ht' : t ∈ Function.support ψ := ht
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp (hsub ht')
    have inside (u : ℝ) (hu : φ u ≠ 0) : 0 < u ∧ u < r := by
      have hu' : u ∈ Function.support b := by
        change b u ≠ 0
        exact fun h => hu (by simp [φ, h])
      rwa [hsupp, Set.mem_Ioo] at hu'
    change φrev y ≠ 0 at hy
    obtain ⟨hx0, hxr⟩ := inside x hx
    obtain ⟨hy0, hyr⟩ := inside (-y) (fun h => hy (by simp [φrev, h]))
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

end GL2WienerIkehara
end
