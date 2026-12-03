import XRegular

/-! # Time-integrated Fourier tails of the native Galerkin evolution

The cutoff radius `N` specifies the solution. A separate real radius `L`
selects its high frequencies at each time. The estimates are uniform in the
solution cutoff and in the length of the forward time interval.
-/

set_option autoImplicit false
open Set MeasureTheory SingularClosure
open MethbokeAddon.EhrenfestObstruction
open scoped Interval BigOperators

namespace StrongMeasureman
noncomputable section

/-- Retain the Fourier coefficients with Euclidean lattice radius strictly above `L`. -/
def highModeCoeff (L : ℝ) (c : FourierCoeff) : FourierCoeff :=
  fun k => if L ^ 2 < (galerkinFreqSq k : ℝ) then c k else 0

/-- Squared spatial L² norm of the tail on the physical spherical cutoff `N`. -/
def highModeEnergy (N : ℕ) (L : ℝ) (c : FourierCoeff) : ℝ :=
  coefficientEnergy N (highModeCoeff L c)

theorem highModeEnergy_eq_physical (N : ℕ) (L : ℝ) (c : FourierCoeff) (hc : SpectralReality c) :
    highModeEnergy N L c = physicalEnergy (finiteSynthesis N (highModeCoeff L c)) := by
  apply (FINITE_PHYSICAL_ENERGY_PARSEVAL N _ _).symm
  intro k i
  have he : galerkinFreqSq (-k) = galerkinFreqSq k := by simp [galerkinFreqSq]
  simp only [highModeCoeff, he]
  split_ifs
  · exact hc k i
  · simp

/-- A pointwise estimate for every coefficient array, independent of the equation. -/
theorem highModeEnergy_mul_sq_le_dissipation (N : ℕ) (L : ℝ) (c : FourierCoeff) :
    (2 * Real.pi * L) ^ 2 * highModeEnergy N L c ≤ coefficientDissipation N c := by
  unfold highModeEnergy coefficientEnergy coefficientDissipation
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hk : L ^ 2 < (galerkinFreqSq k : ℝ)
  · rw [highModeCoeff, if_pos hk, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk.le (sq_nonneg _)) (Complex.normSq_nonneg _)
  · simp only [highModeCoeff, if_neg hk, Pi.zero_apply, map_zero, mul_zero]
    have hfreq : 0 ≤ (galerkinFreqSq k : ℝ) := by exact_mod_cast galerkinFreqSq_nonneg k
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hfreq) (Complex.normSq_nonneg _)

private theorem highModeCoeff_continuousOn {ν : ℝ} {a : Field} {N : ℕ}
    (g : GalerkinSolution ν a N) (L : ℝ) (k : Frequency) (i : Fin 3) :
    ContinuousOn (fun t => highModeCoeff L (g.coeff t) k i) (Ici (0 : ℝ)) := by
  by_cases hk : L ^ 2 < (galerkinFreqSq k : ℝ)
  · simpa only [highModeCoeff, if_pos hk] using g.coefficient_continuous k i
  · simp only [highModeCoeff, if_neg hk, Pi.zero_apply]
    exact continuousOn_const

private theorem highModeEnergy_continuousOn {ν : ℝ} {a : Field} {N : ℕ}
    (g : GalerkinSolution ν a N) (L : ℝ) :
    ContinuousOn (fun t => highModeEnergy N L (g.coeff t)) (Ici (0 : ℝ)) := by
  unfold highModeEnergy coefficientEnergy
  apply continuousOn_finsetSum
  intro k _
  apply continuousOn_finsetSum
  intro i _
  exact Complex.continuous_normSq.comp_continuousOn (highModeCoeff_continuousOn g L k i)

/-- Two high-frequency factors can use the same instantaneous dissipation.
For transfer to an output band `|k| ≤ M < L`, the two radii are `L` and `L - M`. -/
theorem highMode_sqrt_product_le (N : ℕ) (c : FourierCoeff)
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    Real.sqrt (highModeEnergy N L c) * Real.sqrt (highModeEnergy N R c) ≤
      coefficientDissipation N c / ((2 * Real.pi * L) * (2 * Real.pi * R)) := by
  have hroot (r : ℝ) (hr : 0 < r) :
      2 * Real.pi * r * Real.sqrt (highModeEnergy N r c) ≤ Real.sqrt (coefficientDissipation N c) := by
    have h := Real.sqrt_le_sqrt (highModeEnergy_mul_sq_le_dissipation N r c)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (2 * Real.pi * L * Real.sqrt (highModeEnergy N L c)) *
        (2 * Real.pi * R * Real.sqrt (highModeEnergy N R c)) := by ring
    _ ≤ Real.sqrt (coefficientDissipation N c) * Real.sqrt (coefficientDissipation N c) :=
      mul_le_mul (hroot L hL) (hroot R hR) (by positivity) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (coefficientDissipation_nonneg N c)

/-- The native energy identity controls the integrated product by the initial
energy in the solved modes, with no restriction on the forward horizon. -/
theorem integrated_highMode_product {ν : ℝ} (hν : 0 < ν) {a : Field} {N : ℕ}
    (g : GalerkinSolution ν a N) {T L R : ℝ} (hT : 0 ≤ T) (hL : 0 < L) (hR : 0 < R) :
    (∫ t in (0 : ℝ)..T, Real.sqrt (highModeEnergy N L (g.coeff t)) *
        Real.sqrt (highModeEnergy N R (g.coeff t))) ≤
      coefficientEnergy N (datumFourierCoeff a) / (2 * ν * ((2 * Real.pi * L) * (2 * Real.pi * R))) := by
  let d := (2 * Real.pi * L) * (2 * Real.pi * R)
  have hc := (highModeEnergy_continuousOn g L).sqrt.mul (highModeEnergy_continuousOn g R).sqrt
  have hi := (hc.mono (show Icc 0 T ⊆ Ici 0 from fun _ ht => ht.1)).intervalIntegrable_of_Icc (μ := volume) hT
  calc
    _ ≤ ∫ t in (0 : ℝ)..T, coefficientDissipation N (g.coeff t) / d := by
      exact intervalIntegral.integral_mono_on hT hi ((g.coefficientDissipation_intervalIntegrable hT).div_const _)
        (fun t _ => highMode_sqrt_product_le N (g.coeff t) hL hR)
    _ = (∫ t in (0 : ℝ)..T, coefficientDissipation N (g.coeff t)) / d :=
      intervalIntegral.integral_div _ _
    _ ≤ (coefficientEnergy N (datumFourierCoeff a) / (2 * ν)) / d :=
      div_le_div_of_nonneg_right (g.coefficientDissipation_integral_le hν hT) (by dsimp [d]; positivity)
    _ = _ := by rw [div_div]

/-- The squared L² norm of the evolved tail gains two powers of the radius in
the integrated energy estimate, uniformly over all spherical Galerkin cutoffs. -/
theorem canonical_integrated_highModeEnergy (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (n : ℕ) {T L : ℝ} (hT : 0 ≤ T) (hL : 0 < L) :
    (∫ t in (0 : ℝ)..T, highModeEnergy (n + 1) L ((canonicalFamily ν hν a n).coeff t)) ≤
      physicalEnergy a.val / (2 * ν * (2 * Real.pi * L) ^ 2) := by
  have h := integrated_highMode_product hν (canonicalFamily ν hν a n) hT hL hL
  have hnon (t : ℝ) : 0 ≤ highModeEnergy (n + 1) L ((canonicalFamily ν hν a n).coeff t) :=
    coefficientEnergy_nonneg _ _
  simp only [← sq, Real.sq_sqrt (hnon _)] at h
  exact h.trans (div_le_div_of_nonneg_right
    (coefficientEnergy_initial_cutoff_le _ _ a.property.smooth.continuous) (by positivity))

/-- The selected component of the tensor convolution of the two evolved tails.
Both factors use the native cutoff trajectory, and `k` is the output frequency. -/
def highModeTensor (N : ℕ) (L R : ℝ) (c : FourierCoeff) (k : Frequency) (j i : Fin 3) : ℂ :=
  finiteScalarConvolution (cutoffModes N) (fun p => highModeCoeff L c p j)
    (fun q => highModeCoeff R c q i) k

private theorem highModeTensor_norm_le (N : ℕ) (L R : ℝ) (c : FourierCoeff)
    (hs : ∀ k, k ∉ cutoffModes N → ∀ i, c k i = 0) (k : Frequency) (j i : Fin 3) :
    ‖highModeTensor N L R c k j i‖ ≤
      Real.sqrt (highModeEnergy N L c) * Real.sqrt (highModeEnergy N R c) := by
  have hz (r : ℝ) (p : Frequency) (hp : p ∉ cutoffModes N) (l : Fin 3) :
      highModeCoeff r c p l = 0 := by
    by_cases h : r ^ 2 < (galerkinFreqSq p : ℝ) <;> simp [highModeCoeff, h, hs p hp l]
  have hc (r : ℝ) : (finiteSobolev 0 N (highModeCoeff r c)).val = highModeCoeff r c := by
    rw [finiteSobolev_coeff]
    funext p l
    by_cases hp : p ∈ cutoffModes N <;> simp [cutoffCoeff, hp, hz]
  have hn (r : ℝ) : ‖finiteSobolev 0 N (highModeCoeff r c)‖ = Real.sqrt (highModeEnergy N r c) := by
    rw [← Real.sqrt_sq (norm_nonneg _), finiteSobolev_norm_sq]
    simp [highModeEnergy, coefficientEnergy]
  have h := fourierTensorCoefficient_norm_le k j i
    (finiteSobolev 0 N (highModeCoeff L c)) (finiteSobolev 0 N (highModeCoeff R c))
  rw [fourierTensorCoefficient, hc, hc, hn, hn,
    tsum_eq_sum (s := cutoffModes N) (fun p hp => by rw [hz L p hp j, zero_mul])] at h
  exact h

/-- Uniform-in-output and uniform-in-cutoff estimate for the actual quadratic
tensor convolution of the two evolved high-frequency tails. -/
theorem integrated_highModeTensor {ν : ℝ} (hν : 0 < ν) {a : Field} {N : ℕ}
    (g : GalerkinSolution ν a N) (k : Frequency) (j i : Fin 3)
    {T L R : ℝ} (hT : 0 ≤ T) (hL : 0 < L) (hR : 0 < R) :
    (∫ t in (0 : ℝ)..T, ‖highModeTensor N L R (g.coeff t) k j i‖) ≤
      coefficientEnergy N (datumFourierCoeff a) / (2 * ν * ((2 * Real.pi * L) * (2 * Real.pi * R))) := by
  have hf : ContinuousOn (fun t => highModeTensor N L R (g.coeff t) k j i) (Ici (0 : ℝ)) := by
    unfold highModeTensor finiteScalarConvolution
    exact continuousOn_finsetSum _ (fun p _ =>
      (highModeCoeff_continuousOn g L p j).mul (highModeCoeff_continuousOn g R (k-p) i))
  have hg := (highModeEnergy_continuousOn g L).sqrt.mul (highModeEnergy_continuousOn g R).sqrt
  have hs : Icc 0 T ⊆ Ici 0 := fun _ h => h.1
  apply le_trans _ (integrated_highMode_product hν g hT hL hR)
  exact intervalIntegral.integral_mono_on hT ((hf.norm.mono hs).intervalIntegrable_of_Icc hT)
    ((hg.mono hs).intervalIntegrable_of_Icc hT)
    (fun t ht => highModeTensor_norm_le N L R (g.coeff t) (g.mode_support t ht.1) k j i)

private def waveVector (k : Frequency) : Vec := WithLp.toLp 2 (fun i => (k i : ℝ))

private theorem waveVector_norm_sq (k : Frequency) : ‖waveVector k‖ ^ 2 = (galerkinFreqSq k : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [waveVector, galerkinFreqSq]

/-- At a low output frequency, one high input forces the other input above
the smaller radius by the Euclidean triangle inequality on wavevectors. -/
theorem lowOutput_highModeTensor_eq (N : ℕ) {L M : ℝ} (hM : 0 ≤ M) (hML : M < L)
    (c : FourierCoeff) (k : Frequency) (hk : (galerkinFreqSq k : ℝ) ≤ M ^ 2) (j i : Fin 3) :
    finiteScalarConvolution (cutoffModes N) (fun p => highModeCoeff L c p j) (fun q => c q i) k =
      highModeTensor N L (L - M) c k j i := by
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : L ^ 2 < (galerkinFreqSq p : ℝ)
  · have hp' : L < ‖waveVector p‖ := (sq_lt_sq₀ (hM.trans hML.le) (norm_nonneg _)).mp
      (by rwa [waveVector_norm_sq])
    have hk' : ‖waveVector k‖ ≤ M := (sq_le_sq₀ (norm_nonneg _) hM).mp
      (by rwa [waveVector_norm_sq])
    have hv : waveVector k - waveVector (k-p) = waveVector p := by
      ext l
      simp [waveVector]
    have htri := norm_sub_le (waveVector k) (waveVector (k-p))
    rw [hv] at htri
    have hr : L - M < ‖waveVector (k-p)‖ := by linarith
    have hcut : (L-M) ^ 2 < (galerkinFreqSq (k-p) : ℝ) := by
      rw [← waveVector_norm_sq]
      exact (sq_lt_sq₀ (sub_nonneg.mpr hML.le) (norm_nonneg _)).mpr hr
    simp [highModeCoeff, hp, hcut]
  · simp [highModeCoeff, hp]

/-- Integrated feedback of one high input into a fixed low output of the
actual Galerkin tensor, for an arbitrary second input component of the solution. -/
theorem integrated_lowOutput_highMode {ν : ℝ} (hν : 0 < ν) {a : Field} {N : ℕ}
    (g : GalerkinSolution ν a N) (k : Frequency) (j i : Fin 3) {T L M : ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hML : M < L) (hk : (galerkinFreqSq k : ℝ) ≤ M ^ 2) :
    (∫ t in (0 : ℝ)..T, ‖finiteScalarConvolution (cutoffModes N)
      (fun p => highModeCoeff L (g.coeff t) p j) (fun q => g.coeff t q i) k‖) ≤
      coefficientEnergy N (datumFourierCoeff a) /
        (2 * ν * ((2 * Real.pi * L) * (2 * Real.pi * (L-M)))) := by
  simp_rw [lowOutput_highModeTensor_eq N hM hML _ k hk j i]
  exact integrated_highModeTensor hν g k j i hT (hM.trans_lt hML) (sub_pos.mpr hML)

#print axioms integrated_lowOutput_highMode
#print axioms integrated_highModeTensor
#print axioms highModeEnergy_eq_physical
#print axioms highMode_sqrt_product_le
#print axioms integrated_highMode_product
#print axioms canonical_integrated_highModeEnergy
end
end StrongMeasureman
