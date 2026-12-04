import Spine.Bridges.QFAAdmissionPlanarDual
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # O1/M2: literal weak divergence implies spectral transversality

No H1 premise is used. Work with the actual complexified L2 velocity
as a vector-valued tempered distribution. The scalar contraction of
its distributional derivatives vanishes on the native compact real
tests, then on all complex Schwartz tests by compact density. Fourier
differentiation and the local fundamental lemma identify the a.e.
transverse representative. Unbounded coordinate multipliers are only
locally integrable; no global L2 derivative is introduced.

This is a proof-source candidate, pending native validation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AttackOnStokes.Bridges.QFAAdmissionTransverse

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal Topology ContDiff InnerProductSpace SchwartzMap LineDeriv FourierTransform
open D3_QFB.EnergyPath WeakQFDimensional
open QFAAdmissionGradient QFAAdmissionPlanarWork

noncomputable section

abbrev CTest (d : ℕ) := 𝓢(Vec d, ℂ)

private def coord {d : ℕ} (i : Fin d) : CVec d →L[ℂ] ℂ :=
  PiLp.proj 2 (fun _ : Fin d => ℂ) i

private def axis {d : ℕ} (i : Fin d) : Vec d := EuclideanSpace.single i 1

private theorem coord_apply {d : ℕ} (i : Fin d) (z : CVec d) :
    coord i z = z i := rfl

private theorem axis_inner {d : ℕ} (i : Fin d) (ξ : Vec d) :
    inner ℝ ξ (axis i) = ξ i := by
  simp [axis, EuclideanSpace.inner_single_right]

/-- Distributional evaluation followed by a literal coordinate
readout, justified by L2-L2 Holder integrability. -/
theorem distribution_coord {d : ℕ} (c : CL2 d) (q : CTest d) (i : Fin d) :
    ((c : 𝓢'(Vec d,CVec d)) q) i =
      ∫ x : Vec d, q x * c x i := by
  rw [Lp.toTemperedDistribution_apply]
  have hi : Integrable (fun x : Vec d => q x • c x) volume :=
    memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] CVec d →L[ℂ] CVec d).memLp_of_bilin
        1 (q.memLp 2 volume) (Lp.memLp c))
  change coord i (∫ x : Vec d, q x • c x) = _
  rw [← (coord i).integral_comp_comm hi]
  apply integral_congr_ae
  exact .of_forall fun x => by
    rw [map_smul,coord_apply,smul_eq_mul]

/-- This continuous complex-linear functional is minus the
distributional divergence. The sign is immaterial for its vanishing. -/
def divFunctional {d : ℕ} (c : CL2 d) : CTest d →L[ℂ] ℂ :=
  ∑ i : Fin d, (coord i).comp
    ((show CTest d →L[ℂ] CVec d from
      (c : 𝓢'(Vec d,CVec d))).comp
        (lineDerivOpCLM ℂ (CTest d) (axis i)))

theorem divFunctional_eval {d : ℕ} (c : CL2 d) (q : CTest d) :
    divFunctional c q =
      ∑ i : Fin d, ((c : 𝓢'(Vec d,CVec d)) (∂_{axis i} q)) i := by
  simp only [divFunctional,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply]
  rfl

private theorem compact_real_zero {d : ℕ} (u : Field (euclidean d))
    (v : Vec d → Vec d) (hu : (fun x => u x) =ᵐ[volume] v)
    (hdiv : weakDiv (euclidean d) v)
    (q : 𝓢(Vec d,ℝ)) (hq : HasCompactSupport (q : Vec d → ℝ)) :
    divFunctional ((complexify d).compLp u) (q.postcompCLM Complex.ofRealCLM) = 0 := by
  let c : CL2 d := (complexify d).compLp u
  have hv : MemLp v 2 (volume : Measure (Vec d)) :=
    (memLp_congr_ae hu).mp (Lp.memLp u)
  have hi (i : Fin d) : Integrable (fun x : Vec d => dTest i q x * v x i) volume :=
    ((dTest i q).memLp 2 volume).integrable_mul
      (hv.continuousLinearMap_comp (EuclideanSpace.proj (𝕜:=ℝ) i))
  have eq (i : Fin d) :
      ((c : 𝓢'(Vec d,CVec d)) (∂_{axis i} (q.postcompCLM Complex.ofRealCLM))) i =
        ((∫ x : Vec d, dTest i q x * v x i) : ℂ) := by
    rw [lineDeriv_postcomp_ofReal,distribution_coord]
    change (∫ x : Vec d, (dTest i q x : ℂ) * c x i) =
      Complex.ofRealCLM (∫ x : Vec d, dTest i q x * v x i)
    rw [← Complex.ofRealCLM.integral_comp_comm (hi i)]
    apply integral_congr_ae
    filter_upwards [(complexify d).coeFn_compLp u,hu] with x hc hx
    have hc' : c x i = (v x i : ℂ) := by
      change c x = complexify d (u x) at hc
      rw [hc,hx]
      rfl
    rw [hc']
    exact (Complex.ofReal_mul _ _).symm
  have ht : test (euclidean d) q := by
    refine ⟨hq,?_⟩
    intro x
    change ContDiff ℝ ∞ (fun z : Vec d => q (x+z))
    exact (q.smooth ⊤).comp (contDiff_const.add contDiff_id)
  have hz : (∫ x : Vec d, ∑ i : Fin d, dTest i q x * v x i) = 0 := by
    simpa only [dx_dTest,mul_comm] using hdiv q ht
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)] at hz
  change divFunctional c (q.postcompCLM Complex.ofRealCLM) = 0
  rw [divFunctional_eval]
  simp_rw [eq]
  exact_mod_cast hz

/-- All complex Schwartz tests, without a compact-support requirement,
annihilate the actual weak divergence. -/
theorem divFunctional_zero {d : ℕ} (u : Field (euclidean d))
    (v : Vec d → Vec d) (hu : (fun x => u x) =ᵐ[volume] v)
    (hdiv : weakDiv (euclidean d) v) :
    divFunctional ((complexify d).compLp u) = 0 := by
  apply ContinuousLinearMap.ext_on
    ((SchwartzMap.qfa_dense_hasCompactSupport (E:=Vec d) (F:=ℂ)).mono
      Submodule.subset_span)
  intro q hq
  change HasCompactSupport (q : Vec d → ℂ) at hq
  let qr := q.postcompCLM Complex.reCLM
  let qi := q.postcompCLM Complex.imCLM
  have hr : HasCompactSupport (qr : Vec d → ℝ) :=
    hq.comp_left (g:=Complex.reCLM) rfl
  have hi : HasCompactSupport (qi : Vec d → ℝ) :=
    hq.comp_left (g:=Complex.imCLM) rfl
  have split : q = qr.postcompCLM Complex.ofRealCLM +
      Complex.I • qi.postcompCLM Complex.ofRealCLM := by
    apply SchwartzMap.ext
    intro x
    change q x = ((q x).re : ℂ) + Complex.I * ((q x).im : ℂ)
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im (q x)).symm
  rw [split,map_add,map_smul,compact_real_zero u v hu hdiv qr hr,
    compact_real_zero u v hu hdiv qi hi,smul_zero,add_zero]
  simp

/-- The diagonal frequency contraction is locally integrable even when
the whole derivative spectrum is not in L2. -/
def frequencyContraction {d : ℕ} (b : CL2 d) (ξ : Vec d) : ℂ :=
  ∑ i : Fin d, (ξ i : ℂ)*b ξ i

theorem frequencyContraction_locallyIntegrable {d : ℕ} (b : CL2 d) :
    LocallyIntegrable (frequencyContraction b) volume := by
  unfold frequencyContraction
  apply locallyIntegrable_finsetSum
  intro i _
  have hb : MemLp (fun ξ : Vec d => b ξ i) 2 volume :=
    (Lp.memLp b).continuousLinearMap_comp (coord i)
  have hc : Continuous (fun ξ : Vec d => (ξ i : ℂ)) :=
    Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜:=ℝ) i).continuous
  exact MeasureTheory.LocallyIntegrable.continuous_smul hc (hb.locallyIntegrable (by norm_num))

/-- Fourier test differentiation, on the same vector distribution.
The real compact test is converted to a complex Schwartz test only
for evaluating the Fourier identity, never for testing the PDE. -/
theorem fourier_divFunctional_real_test {d : ℕ} (c : CL2 d)
    (q : 𝓢(Vec d,ℝ)) (hq : HasCompactSupport (q : Vec d → ℝ)) :
    divFunctional c (𝓕 (q.postcompCLM Complex.ofRealCLM)) =
      (-(2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ ξ : Vec d, q ξ • frequencyContraction (𝓕 c) ξ := by
  let b : CL2 d := 𝓕 c
  let phi := q.postcompCLM Complex.ofRealCLM
  let K : ℂ := -(2 * (Real.pi : ℂ) * Complex.I)
  have hi (i : Fin d) : Integrable
      (fun ξ : Vec d => q ξ • ((ξ i : ℂ)*b ξ i)) volume := by
    have hb : MemLp (fun ξ : Vec d => b ξ i) 2 volume :=
      (Lp.memLp b).continuousLinearMap_comp (coord i)
    have hc : Continuous (fun ξ : Vec d => (ξ i : ℂ)) :=
      Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜:=ℝ) i).continuous
    have hloc : LocallyIntegrable (fun ξ : Vec d => (ξ i : ℂ)*b ξ i) volume :=
      MeasureTheory.LocallyIntegrable.continuous_smul hc (hb.locallyIntegrable (by norm_num))
    exact hloc.integrable_smul_left_of_hasCompactSupport q.continuous hq
  have eq (i : Fin d) :
      ((c : 𝓢'(Vec d,CVec d)) (∂_{axis i} (𝓕 phi))) i =
        K * (∫ ξ : Vec d, q ξ • ((ξ i : ℂ)*b ξ i)) := by
    rw [SchwartzMap.lineDerivOp_fourier_eq]
    rw [← TemperedDistribution.fourier_apply,Lp.fourier_toTemperedDistribution_eq]
    change (((b : 𝓢'(Vec d,CVec d))
      (K • SchwartzMap.smulLeftCLM ℂ (fun ξ : Vec d => inner ℝ ξ (axis i)) phi)) i) = _
    rw [map_smul,PiLp.smul_apply,smul_eq_mul,distribution_coord]
    congr 1
    apply integral_congr_ae
    exact .of_forall fun ξ => by
      rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),axis_inner]
      change (ξ i : ℝ) • (q ξ : ℂ) * b ξ i = _
      rw [Complex.real_smul,Complex.real_smul]
      ring
  change divFunctional c (𝓕 phi) = K * ∫ ξ : Vec d, q ξ • frequencyContraction b ξ
  rw [divFunctional_eval]
  simp_rw [eq,frequencyContraction,Finset.smul_sum]
  rw [integral_finsetSum Finset.univ (fun i _ => hi i),Finset.mul_sum]

/-- Native spectral transversality for every real L2 field whose literal
compact weak-divergence tests vanish. This statement does not require
a.e. gradient membership or a smoothing hypothesis. -/
theorem weakDiv_fourier_ae {d : ℕ} (u : Field (euclidean d))
    (v : Vec d → Vec d) (hu : (fun x => u x) =ᵐ[volume] v)
    (hdiv : weakDiv (euclidean d) v) :
    ∀ᵐ ξ : Vec d ∂volume,
      ∑ i : Fin d, (ξ i : ℂ)*wholeFourier d u ξ i = 0 := by
  let c : CL2 d := (complexify d).compLp u
  have hz : divFunctional c = 0 := divFunctional_zero u v hu hdiv
  change ∀ᵐ ξ : Vec d ∂volume, frequencyContraction (𝓕 c) ξ = 0
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (frequencyContraction_locallyIntegrable (𝓕 c))
  intro g hg hc
  let q := hc.toSchwartzMap hg
  have h := fourier_divFunctional_real_test c q hc
  rw [hz,ContinuousLinearMap.zero_apply] at h
  have hK : -(2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  exact (mul_eq_zero.mp h.symm).resolve_left hK

/-- In particular, every original native weak trajectory is spectrally
transverse at every nonnegative time, not merely at gradient times. -/
theorem path_fourier_transverse {d : ℕ} {ν : ℝ} {a : Field (euclidean d)}
    (p : LHPath (euclidean d) ν a) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ξ : Vec d ∂volume,
      ∑ i : Fin d, (ξ i : ℂ)*wholeFourier d (p.1 t) ξ i = 0 :=
  weakDiv_fourier_ae (p.1 t) (p.2.raw t) (p.2.represents t ht) (p.2.divFree t ht)

#check @weakDiv_fourier_ae
#check @path_fourier_transverse
#check @frequencyContraction_locallyIntegrable

end
end AttackOnStokes.Bridges.QFAAdmissionTransverse
