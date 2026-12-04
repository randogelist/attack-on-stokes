import Spine.Bridges.QFAAdmissionTransverse
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # O1/M2: low-band density by orthogonality

Instead of dividing an arbitrary L2 spectrum by a frequency coordinate
and then approximating the singular scalar potential, use the
orthogonal complement of the range of compact scalar stream spectra.
The local fundamental lemma shows that a field orthogonal to the range
annihilates the stream multiplier in the interior of the disk.
Transverse fields supported strictly within that disk therefore belong
to the closure of the range.

For the quantitative admission use the original closed disk of
radius R and the test disk of radius 2R. This harmless factor four in
the increment avoids needing any measure-zero sphere result. The
origin alone is removed, which has zero Lebesgue measure.

All proof terms below are candidates for the native build; the
preceding imports have not yet been validated on the assigned worker.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AttackOnStokes.Bridges.QFAAdmissionPlanarDensity

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal Topology ContDiff InnerProductSpace SchwartzMap LineDeriv FourierTransform
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open QFAAdmissionO1 QFAAdmissionGradient QFAAdmissionPlanar
open QFAAdmissionPlanarStream QFAAdmissionPlanarBernstein QFAAdmissionPlanarDual
open QFAAdmissionTransverse QFAAdmissionLowDimensions

noncomputable section

/-- Complex linear realization of the same stream curl used by
the physical real-part readout. -/
def curlCLM : ComplexScalar →L[ℂ] SpectrumTest :=
  (SchwartzMap.postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ (cE 0))).comp
    (lineDerivOpCLM ℂ ComplexScalar (e 1)) -
  (SchwartzMap.postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ (cE 1))).comp
    (lineDerivOpCLM ℂ ComplexScalar (e 0))

theorem curlCLM_eval (q : ComplexScalar) : curlCLM q = complexCurl q := rfl

/-- The actual Schwartz Fourier transform of the actual inverse
Schwartz scalar stream, not a separately supplied multiplier. -/
def freqStream : ComplexScalar →L[ℂ] SpectrumTest :=
  (fourierCLM ℂ SpectrumTest).comp
    (curlCLM.comp (fourierInvCLM ℂ ComplexScalar))

theorem inverse_freqStream (q : ComplexScalar) :
    complexCurl (𝓕⁻ q) = (𝓕⁻ (freqStream q) : SpectrumTest) := by
  change complexCurl (𝓕⁻ q) = 𝓕⁻ (𝓕 (curlCLM (𝓕⁻ q)))
  rw [fourierInv_fourier_eq,curlCLM_eval]

private theorem fourier_postcomp (q : ComplexScalar) (L : ℂ →L[ℂ] CVec 2) :
    (𝓕 (q.postcompCLM L) : SpectrumTest) = (𝓕 q).postcompCLM L := by
  apply SchwartzMap.ext
  intro x
  rw [SchwartzMap.fourier_coe,SchwartzMap.postcompCLM_apply,
    SchwartzMap.fourier_coe,Real.fourier_eq,Real.fourier_eq]
  rw [← L.integral_comp_comm ((Real.fourierIntegral_convergent_iff x).2 q.integrable)]
  apply integral_congr_ae
  exact .of_forall fun ξ => by
    rw [SchwartzMap.postcompCLM_apply]
    simp only [Circle.smul_def,map_smul]

/-- Pointwise stream multiplier identity with the exact native
normalization. In particular there is no derivative of the spectrum. -/
theorem freqStream_eval (q : ComplexScalar) (ξ : Plane) :
    freqStream q ξ = q ξ • streamMultiplier ξ := by
  change (𝓕 (curlCLM (𝓕⁻ q)) : SpectrumTest) ξ = _
  unfold curlCLM
  change (𝓕
    (((∂_{e 1} (𝓕⁻ q : ComplexScalar)).postcompCLM
        (ContinuousLinearMap.toSpanSingleton ℂ (cE 0))) -
      ((∂_{e 0} (𝓕⁻ q : ComplexScalar)).postcompCLM
        (ContinuousLinearMap.toSpanSingleton ℂ (cE 1)))) : SpectrumTest) ξ = _
  rw [fourier_sub,fourier_postcomp,fourier_postcomp,
    SchwartzMap.fourier_lineDerivOp_eq,SchwartzMap.fourier_lineDerivOp_eq,
    fourier_fourierInv_eq]
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [streamMultiplier,streamFactor,cE,e,PiLp.add_apply,PiLp.sub_apply,
      PiLp.smul_apply,PiLp.single_apply,SchwartzMap.smulLeftCLM_apply_apply
        (by fun_prop),EuclideanSpace.inner_single_right,Complex.real_smul,smul_eq_mul] <;>
    ring

def openDisk (R : ℝ) : Set Plane := {ξ | radius ξ < R}

theorem isOpen_openDisk (R : ℝ) : IsOpen (openDisk R) := by
  apply isOpen_lt _ continuous_const
  unfold radius
  fun_prop

/-- A linear subspace of scalar Schwartz spectra vanishing outside
the open test disk. It contains every smooth compact test supported
in that disk, without needing a compact-density theorem on the disk. -/
def scalarBand (R : ℝ) : Submodule ℂ ComplexScalar where
  carrier := {q | ∀ ξ ∉ openDisk R, q ξ = 0}
  zero_mem' := by intro ξ _; rfl
  add_mem' := by
    intro q r hq hr ξ hx
    change q ξ + r ξ = 0
    rw [hq ξ hx,hr ξ hx,add_zero]
  smul_mem' := by
    intro c q hq ξ hx
    change c • q ξ = 0
    rw [hq ξ hx,smul_zero]

def streamL2 : ComplexScalar →L[ℂ] CL2 2 :=
  (SchwartzMap.toLpCLM ℂ (CVec 2) 2 volume).comp freqStream

def streamRange (R : ℝ) : Submodule ℂ (CL2 2) :=
  (scalarBand R).map streamL2.toLinearMap

theorem freqStream_band {R : ℝ} {q : ComplexScalar} (hq : q ∈ scalarBand R) :
    BandSupported R (freqStream q) := by
  intro ξ hξ
  rw [freqStream_eval,hq ξ (by exact not_lt.mpr hξ.le),zero_smul]

private theorem multiplier_continuous_coord (i : Fin 2) :
    Continuous (fun ξ : Plane => streamMultiplier ξ i) := by
  fin_cases i <;>
    simp only [streamMultiplier,PiLp.add_apply,PiLp.single_apply,Fin.isValue,
      Fin.zero_ne_one,Fin.one_ne_zero,if_false,if_true,add_zero,zero_add] <;>
    fun_prop

private def annihilator (z : CL2 2) (ξ : Plane) : ℂ :=
  ⟪streamMultiplier ξ,z ξ⟫_ℂ

private theorem annihilator_local (z : CL2 2) :
    LocallyIntegrable (annihilator z) volume := by
  have eq : annihilator z = fun ξ : Plane =>
      ∑ i : Fin 2, star (streamMultiplier ξ i) * z ξ i := by
    funext ξ
    simp [annihilator,PiLp.inner_apply,RCLike.inner_apply,mul_comm]
  rw [eq]
  apply locallyIntegrable_finsetSum
  intro i _
  have hz : MemLp (fun ξ : Plane => z ξ i) 2 volume :=
    (Lp.memLp z).continuousLinearMap_comp
      (PiLp.proj 2 (fun _ : Fin 2 => ℂ) i)
  have hc : Continuous (fun ξ : Plane => star (streamMultiplier ξ i)) :=
    continuous_star.comp (multiplier_continuous_coord i)
  exact MeasureTheory.LocallyIntegrable.continuous_smul hc
    (hz.locallyIntegrable (by norm_num))

/-- The exact orthogonality test on the open Fourier disk. Real
compact scalar tests suffice because the complex-valued contraction
is locally integrable. -/
theorem orthogonal_annihilator {R : ℝ} (z : CL2 2)
    (hz : z ∈ (streamRange R)ᗮ) :
    ∀ᵐ ξ : Plane ∂volume, ξ ∈ openDisk R → annihilator z ξ = 0 := by
  apply (isOpen_openDisk R).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((annihilator_local z).locallyIntegrableOn _)
  intro g hg hc hs
  let q : ComplexScalar := (hc.toSchwartzMap hg).postcompCLM Complex.ofRealCLM
  have hq : q ∈ scalarBand R := by
    intro ξ hx
    change (g ξ : ℂ) = 0
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hs hm)),Complex.ofReal_zero]
  have hw : streamL2 q ∈ streamRange R := ⟨q,hq,rfl⟩
  have hinner := (Submodule.mem_orthogonal _ _).mp hz (streamL2 q) hw
  change ⟪(freqStream q).toLp 2 (volume : Measure Plane),z⟫_ℂ = 0 at hinner
  rw [L2.inner_def] at hinner
  rw [← hinner]
  apply integral_congr_ae
  filter_upwards [(freqStream q).coeFn_toLp 2 volume] with ξ hξ
  rw [hξ,freqStream_eval,inner_smul_left]
  change g ξ • annihilator z ξ = star (g ξ : ℂ) * annihilator z ξ
  rw [Complex.star_def,Complex.conj_ofReal,Complex.real_smul]

/-- Every L2 transverse field supported in the open disk is in the
closure of the genuine stream test range. No potential integrability,
annular density, or Hermitian approximation premise occurs. -/
theorem transverse_mem_closure {R : ℝ} (b : CL2 2)
    (support : ∀ᵐ ξ : Plane ∂volume, ξ ∉ openDisk R → b ξ = 0)
    (transverse : ∀ᵐ ξ : Plane ∂volume,
      (ξ 0 : ℂ)*b ξ 0+(ξ 1 : ℂ)*b ξ 1 = 0) :
    b ∈ (streamRange R).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro z hz
  apply inner_eq_zero_symm.mp
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  have hzero : ∀ᵐ ξ : Plane ∂volume, ξ ≠ 0 := by
    rw [ae_iff]
    have eq : {ξ : Plane | ¬ ξ ≠ 0} = ({0} : Set Plane) := by
      ext ξ
      simp
    rw [eq,measure_singleton]
  filter_upwards [support,transverse,orthogonal_annihilator z hz,hzero] with ξ hs ht ha hξ
  by_cases hb : ξ ∈ openDisk R
  · rw [← scalarPreimage_right ξ (b ξ) hξ ht,inner_smul_left]
    change star (scalarPreimage ξ (b ξ)) * annihilator z ξ = 0
    rw [ha hb,mul_zero]
  · rw [hs hb,zero_inner]

/-- Literal low-pass L2 field in the original closed disk. -/
def lowPass (R : ℝ) (b : CL2 2) : CL2 2 :=
  ((Lp.memLp b).indicator (by unfold disk; exact measurableSet_closedBall)).toLp
    ((disk R).indicator (fun ξ => b ξ))

theorem lowPass_ae (R : ℝ) (b : CL2 2) :
    (fun ξ => lowPass R b ξ) =ᵐ[volume] (disk R).indicator (fun ξ => b ξ) :=
  MemLp.coeFn_toLp _

/-- The closed disk R is strictly inside the open disk 2R.
This is the only enlargement made in the quantitative proof. -/
theorem lowPass_mem_closure {R : ℝ} (hR : 0 < R) (b : CL2 2)
    (ht : ∀ᵐ ξ : Plane ∂volume, (ξ 0 : ℂ)*b ξ 0+(ξ 1 : ℂ)*b ξ 1 = 0) :
    lowPass R b ∈ (streamRange (2*R)).topologicalClosure := by
  apply transverse_mem_closure
  · filter_upwards [lowPass_ae R b] with ξ he
    intro hs
    have hd : ξ ∉ disk R := by
      intro hh
      apply hs
      exact (mem_disk_iff.mp hh).trans_lt (by linarith)
    rw [he,indicator_of_notMem hd]
  · filter_upwards [lowPass_ae R b,ht] with ξ he h
    rw [he]
    by_cases hd : ξ ∈ disk R
    · rw [indicator_of_mem hd]
      exact h
    · rw [indicator_of_notMem hd]
      simp

theorem lowPass_pair (R : ℝ) (b z : CL2 2) :
    ⟪b,lowPass R z⟫_ℂ = ⟪lowPass R b,lowPass R z⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lowPass_ae R b,lowPass_ae R z] with ξ hb hz
  rw [hb,hz]
  by_cases h : ξ ∈ disk R
  · rw [indicator_of_mem h,indicator_of_mem h]
  · rw [indicator_of_notMem h,indicator_of_notMem h,inner_zero_right,inner_zero_right]

private theorem sqEnergy (b : CL2 2) :
    ENNReal.ofReal (‖b‖^2) = ∫⁻ ξ : Plane, ENNReal.ofReal (‖b ξ‖^2) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable b)).mp (Lp.memLp b)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _)]
  congr 1
  have h := congrArg Complex.re (L2.inner_def (𝕜:=ℂ) b b)
  rw [← integral_re] at h
  · simpa only [← norm_sq_eq_re_inner] using h
  · exact L2.integrable_inner b b

/-- The cutoff charge is not a substitute norm: it is exactly the
squared L2 norm of the original physical Fourier low-pass field. -/
theorem lowPass_sq (a : Field (euclidean 2)) {R : ℝ} (hR : 0 ≤ R) :
    ENNReal.ofReal (‖lowPass R (wholeFourier 2 a)‖^2) = lowSq 2 a (R^2) := by
  rw [sqEnergy,lowSq,lowSet_square hR]
  rw [← lintegral_indicator (by unfold disk; exact measurableSet_closedBall)]
  apply lintegral_congr_ae
  filter_upwards [lowPass_ae R (wholeFourier 2 a)] with ξ he
  rw [he]
  by_cases h : ξ ∈ disk R
  · rw [indicator_of_mem h,indicator_of_mem h]
    simp [density]
  · rw [indicator_of_notMem h,indicator_of_notMem h]
    simp

/-- The actual increment estimate extends to the closure of the stream
test space by continuity in the genuine L2 Hilbert norm. -/
theorem lowPass_increment {ν : ℝ} {a : Field (euclidean 2)}
    (hν : 0 < ν) (p : LHPath (euclidean 2) ν a)
    {t R : ℝ} (ht : 0 ≤ t) (hR : 0 < R) :
    ‖lowPass R (wholeFourier 2 (p.1 t))‖ ≤
      ‖lowPass R (wholeFourier 2 a)‖ +
      4*t*R^2*(2*(Real.sqrt Real.pi/(2*Real.pi)*‖a‖^2+ν*‖a‖)) := by
  let U := wholeFourier 2 (p.1 t)
  let A := wholeFourier 2 a
  let b := lowPass R U
  let C := 2*(Real.sqrt Real.pi/(2*Real.pi)*‖a‖^2+ν*‖a‖)
  let K := 4*t*R^2*C
  let good : Set (CL2 2) := {w | (⟪U,w⟫_ℂ).re - (⟪A,w⟫_ℂ).re ≤ K*‖w‖}
  have closed : IsClosed good := by
    change IsClosed {w : CL2 2 | (⟪U,w⟫_ℂ).re - (⟪A,w⟫_ℂ).re ≤ K*‖w‖}
    exact isClosed_le (by fun_prop) (by fun_prop)
  have sub : (streamRange (2*R) : Set (CL2 2)) ⊆ good := by
    rintro w ⟨q,hq,rfl⟩
    have h := complex_band_increment hν p (𝓕⁻ q) (freqStream q)
      (R:=2*R) (r:=0) (t:=t) (by positivity) (freqStream_band hq)
      (inverse_freqStream q) le_rfl ht
    rw [p.2.initial,sub_zero] at h
    change (⟪U,(freqStream q).toLp 2 volume⟫_ℂ).re -
      (⟪A,(freqStream q).toLp 2 volume⟫_ℂ).re ≤ K*‖(freqStream q).toLp 2 volume‖
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    convert h using 1 <;> dsimp [K,C,U,A] <;> ring
  have transverse : ∀ᵐ ξ : Plane ∂volume,
      (ξ 0 : ℂ)*U ξ 0+(ξ 1 : ℂ)*U ξ 1=0 := by
    simpa only [Fin.sum_univ_two] using path_fourier_transverse p ht
  have mem : b ∈ (streamRange (2*R)).topologicalClosure :=
    lowPass_mem_closure hR U transverse
  have hb : b ∈ good := closed.closure_subset sub mem
  change (⟪U,b⟫_ℂ).re - (⟪A,b⟫_ℂ).re ≤ K*‖b‖ at hb
  have hU : (⟪U,b⟫_ℂ).re = ‖b‖^2 := by
    change (⟪U,lowPass R U⟫_ℂ).re = ‖lowPass R U‖^2
    rw [lowPass_pair]
    exact (norm_sq_eq_re_inner _).symm
  have hA : (⟪A,b⟫_ℂ).re ≤ ‖lowPass R A‖*‖b‖ := by
    change (⟪A,lowPass R U⟫_ℂ).re ≤ ‖lowPass R A‖*‖lowPass R U‖
    rw [lowPass_pair]
    exact re_inner_le_norm _ _
  change ‖b‖ ≤ ‖lowPass R A‖ + K
  have hK : 0 ≤ K := by dsimp [K,C]; positivity
  by_cases hz : ‖b‖ = 0
  · rw [hz]; positivity
  · have hp : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hb,hU,hA]

/-- The literal planar low-band control needed by the logarithmic
dissipation argument. All constants are uniform over native paths. -/
theorem lowBandControl (ν : ℝ) (hν : 0 < ν) : LowBandControl ν := by
  intro a _
  let C := 4*(2*(Real.sqrt Real.pi/(2*Real.pi)*‖a‖^2+ν*‖a‖))
  refine ⟨2*C^2,by positivity,?_⟩
  intro p t k ht hk
  let R := Real.sqrt k
  have hR : 0 < R := Real.sqrt_pos.2 hk
  have hs : R^2=k := Real.sq_sqrt hk.le
  let b := lowPass R (wholeFourier 2 (p.1 t))
  let b0 := lowPass R (wholeFourier 2 a)
  have h := lowPass_increment hν p ht hR
  change ‖b‖ ≤ ‖b0‖ + 4*t*R^2*(2*(Real.sqrt Real.pi/(2*Real.pi)*‖a‖^2+ν*‖a‖)) at h
  rw [hs] at h
  have he : ‖b‖ ≤ ‖b0‖+C*(t*k) := by
    convert h using 1 <;> dsimp [C] <;> ring
  have hsquare : ‖b‖^2 ≤ 2*‖b0‖^2 + (2*C^2)*(t*k)^2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) he 2
    nlinarith only [h1,sq_nonneg (‖b0‖-C*(t*k))]
  have e1 : ENNReal.ofReal (‖b‖^2) = lowSq 2 (p.1 t) k := by
    rw [← hs]
    exact lowPass_sq (p.1 t) hR.le
  have e0 : ENNReal.ofReal (‖b0‖^2) = lowSq 2 a k := by
    rw [← hs]
    exact lowPass_sq a hR.le
  rw [← e1,← e0]
  have he2 := ENNReal.ofReal_le_ofReal hsquare
  rwa [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),show ENNReal.ofReal 2 = 2 by norm_num] at he2

/-- Prepared planar O1 proof, with the original physical weak solution
contract and no supplied low-frequency bound. This is not a build receipt. -/
theorem QFA2_GGH_DIMENSIONAL_ADMISSION {D ν : ℝ}
    (hD : 0 < D) (hν : 0 < ν) :
    HilbertAdmission (euclidean 2) (wholeSq 2 0) D ν :=
  QFA2_admission_of_lowBand hD hν (lowBandControl ν hν)

theorem QFA234_GGH_DIMENSIONAL_ADMISSION (d : ℕ) (hd : 2 ≤ d) (hd' : d ≤ 4)
    {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) :
    HilbertAdmission (euclidean d) (wholeSq d (d-2)) D ν := by
  have h : d=2 ∨ d=3 ∨ d=4 := by omega
  rcases h with rfl | rfl | rfl
  · exact QFA2_GGH_DIMENSIONAL_ADMISSION hD hν
  · exact QFA3_GGH_DIMENSIONAL_ADMISSION hD hν
  · exact QFA4_GGH_DIMENSIONAL_ADMISSION hD hν

#check @transverse_mem_closure
#check @lowPass_sq
#check @lowPass_increment
#check @lowBandControl
#check @QFA234_GGH_DIMENSIONAL_ADMISSION

end
end AttackOnStokes.Bridges.QFAAdmissionPlanarDensity
