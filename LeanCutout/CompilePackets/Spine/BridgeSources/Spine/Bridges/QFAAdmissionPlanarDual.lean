import Spine.Bridges.QFAAdmissionPlanarWork

/-! # O1/M2: complex stream dual tests

Take the real part only after constructing the complex inverse Fourier
stream. This avoids imposing Hermitian symmetry on the approximating
scalar spectra. The native real momentum increment gives the real part
of the complex Plancherel pairing, with the same bound.

The pointwise scalar preimage of a transverse field away from zero is
also constructed. Annular L2 approximation by smooth scalar potentials,
and the physical weak-divergence to spectral-transversality adapter,
remain separate obligations. This file is a proof-source candidate,
not a native compilation or final certification receipt.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AttackOnStokes.Bridges.QFAAdmissionPlanarDual

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal Topology ContDiff InnerProductSpace SchwartzMap LineDeriv FourierTransform
open D3_QFB.EnergyPath WeakQFDimensional
open QFAAdmissionGradient QFAAdmissionPlanarStream
open QFAAdmissionPlanarBernstein QFAAdmissionPlanarTime QFAAdmissionPlanarWork

noncomputable section

abbrev ComplexScalar := 𝓢(Plane,ℂ)

/-- Componentwise real-part readout on the exact native vector carrier. -/
def reVector : CVec 2 →L[ℝ] Plane :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi (fun i : Fin 2 =>
      Complex.reCLM.comp (PiLp.proj 2 (fun _ : Fin 2 => ℂ) i)))

@[simp] theorem reVector_apply (z : CVec 2) (i : Fin 2) :
    reVector z i = (z i).re := rfl

theorem reVector_norm_le (z : CVec 2) : ‖reVector z‖ ≤ ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  rw [reVector_apply]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm (z i)) 2

def cE (i : Fin 2) : CVec 2 := EuclideanSpace.single i 1

/-- Spatial curl of a complex scalar Schwartz function, in the same
orientation as the already constructed real spatialStream. -/
def complexCurl (psi : ComplexScalar) : SpectrumTest :=
  (dTest (d:=2) 1 psi).postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ (cE 0)) -
  (dTest (d:=2) 0 psi).postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ (cE 1))

theorem curl_re (psi : ComplexScalar) :
    spatialStream (psi.postcompCLM Complex.reCLM) =
      (complexCurl psi).postcompCLM reVector := by
  apply SchwartzMap.ext
  intro x
  change (dTest (d:=2) 1 (psi.postcompCLM Complex.reCLM) x) • e 0 -
      (dTest (d:=2) 0 (psi.postcompCLM Complex.reCLM) x) • e 1 =
    reVector (dTest (d:=2) 1 psi x • cE 0 - dTest (d:=2) 0 psi x • cE 1)
  have h1 := congrArg (fun q : SpatialScalar => q x)
    (dTest_postcomp Complex.reCLM psi (1:Fin 2))
  have h0 := congrArg (fun q : SpatialScalar => q x)
    (dTest_postcomp Complex.reCLM psi (0:Fin 2))
  change (dTest (d:=2) 1 psi x).re = dTest (d:=2) 1 (psi.postcompCLM Complex.reCLM) x at h1
  change (dTest (d:=2) 0 psi x).re = dTest (d:=2) 0 (psi.postcompCLM Complex.reCLM) x at h0
  rw [← h1,← h0]
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [e,cE,PiLp.sub_apply,PiLp.smul_apply,PiLp.single_apply,smul_eq_mul]

/-- The L2 contraction is for the actual Schwartz-to-Lp realization. -/
theorem reTest_norm_le (v : SpectrumTest) :
    ‖(v.postcompCLM reVector).toLp 2 (volume : Measure Plane)‖ ≤
      ‖v.toLp 2 (volume : Measure Plane)‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(v.postcompCLM reVector).coeFn_toLp 2 volume,
    v.coeFn_toLp 2 volume] with x hx hy
  rw [hx,hy]
  exact reVector_norm_le (v x)

private theorem inner_real_part (u : Plane) (v : CVec 2) :
    (⟪complexify 2 u,v⟫_ℂ).re = ⟪u,reVector v⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_two,Fin.sum_univ_two]
  change ((v 0 * star (↑(u 0):ℂ)) + (v 1 * star (↑(u 1):ℂ))).re =
    inner ℝ (u 0) ((v 0).re) + inner ℝ (u 1) ((v 1).re)
  simp [Complex.mul_re,Real.inner_apply,mul_comm]

/-- No Hermitian premise on the complex test is needed: the real
part of its native complex L2 pairing is the real physical pairing. -/
theorem physical_real_pair (u : Field (euclidean 2)) (v : SpectrumTest) :
    (⟪(complexify 2).compLp u,v.toLp 2 (volume : Measure Plane)⟫_ℂ).re =
      ⟪u,(v.postcompCLM reVector).toLp 2 (volume : Measure Plane)⟫_ℝ := by
  let c := (complexify 2).compLp u
  let w := v.toLp 2 (volume : Measure Plane)
  change (⟪c,w⟫_ℂ).re = _
  rw [L2.inner_def,L2.inner_def]
  change Complex.reCLM (∫ x : Plane, ⟪c x,w x⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner c w)]
  apply integral_congr_ae
  filter_upwards [(complexify 2).coeFn_compLp u,v.coeFn_toLp 2 volume,
    (v.postcompCLM reVector).coeFn_toLp 2 volume] with x hc hv hr
  change (⟪c x,w x⟫_ℂ).re = ⟪u x,(v.postcompCLM reVector).toLp 2 volume x⟫_ℝ
  rw [show c x = complexify 2 (u x) from hc,show w x = v x from hv,hr]
  exact inner_real_part (u x) (v x)

/-- Exact spectral readout using the very same wholeFourier transform. -/
theorem spectral_real_pair (u : Field (euclidean 2)) (f : SpectrumTest) :
    (⟪wholeFourier 2 u,f.toLp 2 (volume : Measure Plane)⟫_ℂ).re =
      ⟪u,((𝓕⁻ f : SpectrumTest).postcompCLM reVector).toLp 2 volume⟫_ℝ := by
  let v : SpectrumTest := 𝓕⁻ f
  have hf : 𝓕 (v.toLp 2 (volume : Measure Plane)) = f.toLp 2 volume := by
    rw [SchwartzMap.toLp_fourier_eq]
    simp [v]
  change (⟪𝓕 ((complexify 2).compLp u),f.toLp 2 volume⟫_ℂ).re =
    ⟪u,(v.postcompCLM reVector).toLp 2 volume⟫_ℝ
  rw [← hf,Lp.inner_fourier_eq]
  exact physical_real_pair u v

/-- The real-part readout of a complex band stream inherits the exact
first and second derivative estimates. The test itself is a genuine
real spatial stream, not a complex test substituted into the PDE. -/
theorem complex_band_increment {ν : ℝ} {a : Field (euclidean 2)}
    (hν : 0 < ν) (p : LHPath (euclidean 2) ν a)
    (psi : ComplexScalar) (f : SpectrumTest) {R r t : ℝ}
    (hR : 0 ≤ R) (hf : BandSupported R f)
    (realization : complexCurl psi = (𝓕⁻ f : SpectrumTest))
    (hr : 0 ≤ r) (hrt : r ≤ t) :
    ‖(⟪wholeFourier 2 (p.1 t),f.toLp 2 (volume : Measure Plane)⟫_ℂ).re -
      (⟪wholeFourier 2 (p.1 r),f.toLp 2 volume⟫_ℂ).re‖ ≤
      (t-r)*R^2*(2*(Real.sqrt Real.pi/(2*Real.pi)*‖a‖^2+ν*‖a‖))*
        ‖f.toLp 2 volume‖ := by
  let q := psi.postcompCLM Complex.reCLM
  let v : SpectrumTest := 𝓕⁻ f
  have he : spatialStream q = v.postcompCLM reVector := by
    rw [show q = psi.postcompCLM Complex.reCLM from rfl,curl_re,realization]
  let B := (Real.sqrt Real.pi/(2*Real.pi))*R^2*‖f.toLp 2 volume‖
  let C := R^2*‖f.toLp 2 volume‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have first (i : Fin 2) (x : Plane) : ‖dTest i (spatialStream q) x‖ ≤ B := by
    rw [he,← dTest_postcomp]
    change ‖reVector (dTest i v x)‖ ≤ B
    exact (reVector_norm_le _).trans (bernstein_first f hR hf i x)
  have second (i : Fin 2) : ‖(dTest i (dTest i (spatialStream q))).toLp 2 volume‖ ≤ C := by
    rw [he,← dTest_postcomp,← dTest_postcomp]
    exact (reTest_norm_le (dTest i (dTest i v))).trans (bernstein_second f hR hf i i)
  rw [spectral_real_pair,spectral_real_pair]
  change ‖tracePairing p (v.postcompCLM reVector) t -
    tracePairing p (v.postcompCLM reVector) r‖ ≤ _
  rw [← he]
  calc
    _ ≤ (t-r)*(2*(B*‖a‖^2+ν*‖a‖*C)) :=
      native_stream_increment hν p q hB hC first second hr hrt
    _ = _ := by dsimp [B,C]; ring

/-- Fourier stream multiplier, with the exact cycle-frequency factor. -/
def streamFactor : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem streamFactor_ne_zero : streamFactor ≠ 0 := by
  unfold streamFactor
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

def streamMultiplier (ξ : Plane) : CVec 2 :=
  EuclideanSpace.single 0 (streamFactor*(ξ 1 : ℂ)) +
  EuclideanSpace.single 1 (-streamFactor*(ξ 0 : ℂ))

/-- The planar transverse scalar preimage is defined pointwise; its
value at zero is irrelevant. Annular restriction, not a global inverse
Sobolev assumption, will be used to obtain finite L2 potential energy. -/
def scalarPreimage (ξ : Plane) (b : CVec 2) : ℂ :=
  ((ξ 1 : ℂ)*b 0 - (ξ 0 : ℂ)*b 1) /
    (streamFactor*((ξ 0 : ℂ)^2+(ξ 1 : ℂ)^2))

theorem scalarPreimage_right (ξ : Plane) (b : CVec 2)
    (hξ : ξ ≠ 0) (hb : (ξ 0 : ℂ)*b 0 + (ξ 1 : ℂ)*b 1 = 0) :
    scalarPreimage ξ b • streamMultiplier ξ = b := by
  have hsR : (ξ 0)^2+(ξ 1)^2 ≠ 0 := by
    intro hz
    have h : ‖ξ‖^2 = 0 := by
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,hz]
    apply hξ
    apply norm_eq_zero.mp
    nlinarith only [h,norm_nonneg ξ]
  have hs : (ξ 0 : ℂ)^2+(ξ 1 : ℂ)^2 ≠ 0 := by exact_mod_cast hsR
  apply PiLp.ext
  intro i
  have hden := mul_ne_zero streamFactor_ne_zero hs
  fin_cases i
  · change scalarPreimage ξ b * streamMultiplier ξ 0 = b 0
    have hm : streamMultiplier ξ 0 = streamFactor*(ξ 1 : ℂ) := by
      simp [streamMultiplier,PiLp.add_apply,PiLp.single_apply]
    rw [hm,scalarPreimage,div_mul_eq_mul_div]
    apply (div_eq_iff hden).mpr
    linear_combination -streamFactor*(ξ 0 : ℂ)*hb
  · change scalarPreimage ξ b * streamMultiplier ξ 1 = b 1
    have hm : streamMultiplier ξ 1 = -streamFactor*(ξ 0 : ℂ) := by
      simp [streamMultiplier,PiLp.add_apply,PiLp.single_apply]
    rw [hm,scalarPreimage,div_mul_eq_mul_div]
    apply (div_eq_iff hden).mpr
    linear_combination -streamFactor*(ξ 1 : ℂ)*hb

#check @reVector_norm_le
#check @curl_re
#check @spectral_real_pair
#check @complex_band_increment
#check @scalarPreimage_right

end
end AttackOnStokes.Bridges.QFAAdmissionPlanarDual
