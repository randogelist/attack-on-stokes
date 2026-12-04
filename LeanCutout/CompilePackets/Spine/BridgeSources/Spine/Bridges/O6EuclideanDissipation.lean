import Spine.Bridges.O6EuclideanEnergyReadout
import Spine.Bridges.CriticalSmoothingTrace

/-!
# O6: Euclidean first-derivative classes and physical dissipation

Work in the actual inhomogeneous Euclidean graph. The real angular
coordinate divided by sqrt(m) is bounded by one, without a lower
bound on the homogeneous frequency. Multiplication by i times this
odd symbol preserves Hermitian reality. Thus each directional
derivative has a real L² representative via the inverse Plancherel
decoder. These are continuous linear readouts of the high coordinate.

Their squared norms sum to the exact native kinetic dissipation,
including the factor sqrt((m-1)/m). In particular no periodic
spectral-gap assumption is imported into the Euclidean chart.

The distributional test identity, joint spacetime realization and
full physical momentum equation remain separate obligations.
Source preparation only; no compiler or fixed-law closure claimed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AttackOnStokes.Bridges.O6EuclideanDissipation

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open scoped ENNReal Topology InnerProductSpace FourierTransform ComplexConjugate BigOperators
open WeakQFDimensional DimensionalGGHMMSM
open O6EuclideanEnergyReadout
open QFAAdmissionGradient (CVec CL2 wholeFourier_norm)
noncomputable section

variable (q : ℕ)
local notation "d" => (q+2)
local notation "X" => FourierTrace.Euclidean d
local notation "G" => FourierTrace.euclidean d
local notation "M" => D3_QFB.EnergyPath.euclidean d
local notation "E" => D3_QFB.EnergyPath.Field M
local notation "s" => ((q:ℝ)/2)
local notation "K" => CriticalMetric.Q (CriticalMetric.kinetic G) q
local notation "B" => CriticalDuhamel.Euclidean.convection q

def angular (i : Fin d) (ξ : X) : ℝ := 2*Real.pi*ξ i

def factor (i : Fin d) (ξ : X) : ℝ :=
  angular q i ξ / Real.sqrt (G.m ξ)

theorem angular_sum_sq (ξ : X) :
    (∑ i : Fin d, (angular q i ξ)^2)=StokesSpectrum.wave G true ξ := by
  simp only [angular,mul_pow,← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq]
  change (2*Real.pi)^2*‖ξ‖^2=1+4*Real.pi^2*‖ξ‖^2-1
  ring

theorem factor_norm (i : Fin d) (ξ : X) : |factor q i ξ|≤1 := by
  have hm : 0<G.m ξ := zero_lt_one.trans_le (G.one_le ξ)
  have h := (CriticalSmoothingTrace.euclideanDirection (d:=d) i).bound ξ
  change |2*Real.pi*ξ i|≤(CriticalMetric.physical G true).ρ ξ at h
  have hg := (CriticalMetric.physical G true).bound ξ
  rw [factor,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_one (Real.sqrt_pos.mpr hm)).mpr (h.trans hg)

def phase (i : Fin d) (ξ : X) : ℂ :=
  (factor q i ξ:ℂ)*Complex.I

theorem phase_norm (i : Fin d) (ξ : X) : ‖phase q i ξ‖≤1 := by
  rw [phase,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact factor_norm q i ξ

theorem phase_measurable (i : Fin d) : Measurable (phase q i) := by
  unfold phase factor angular
  exact ((Complex.continuous_ofReal.measurable.comp
    ((measurable_const.mul (PiLp.continuous_apply 2 _ i).measurable).div
      G.meas.sqrt))).mul measurable_const

theorem phase_reflect (i : Fin d) (ξ : X) :
    phase q i (-ξ)=conj (phase q i ξ) := by
  change ((angular q i (-ξ)/Real.sqrt (G.m (-ξ)):ℝ):ℂ)*Complex.I=_
  rw [show G.m (-ξ)=G.m ξ from G.even ξ]
  simp [phase,angular,factor,Complex.conj_I,PiLp.neg_apply] <;> ring

def phaseLp (i : Fin d) : Lp ℂ ∞ (volume : Measure X) :=
  (memLp_top_of_bound (phase_measurable q i).aestronglyMeasurable 1
    (.of_forall fun ξ => phase_norm q i ξ)).toLp (phase q i)

theorem phaseLp_ae (i : Fin d) :
    (fun ξ => phaseLp q i ξ)=ᵐ[volume] phase q i :=
  MemLp.coeFn_toLp _

/-- Bounded odd-imaginary Fourier multiplier on the full complex L²
space. It is not necessary to divide by |ξ| or to remove ξ=0. -/
def phaseOp (i : Fin d) : CL2 d →L[ℂ] CL2 d :=
  (ContinuousLinearMap.lsmul ℂ ℂ (E:=CVec d)).holderL
    volume ∞ 2 2 (phaseLp q i)

theorem phaseOp_ae (i : Fin d) (u : CL2 d) :
    (fun ξ => phaseOp q i u ξ)=ᵐ[volume] fun ξ => phase q i ξ • u ξ := by
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ (E:=CVec d)).coeFn_holder
    (r:=2) (phaseLp q i) u,phaseLp_ae q i] with ξ h₁ h₂
  rw [h₂] at h₁
  exact h₁

/-- The kinetic multiplier removes exactly the critical Sobolev
weight; the scalar radius here is one, not the physical radius. -/
theorem kinetic_symbol (ξ : X) :
    (CriticalMetric.symbol (CriticalMetric.kinetic G) q).g ξ=G.m ξ^(-s/2) := by
  change Real.sqrt (1^q / G.m ξ^s)=_
  rw [one_pow,one_div,Real.sqrt_eq_rpow,← Real.rpow_neg
    (zero_le_one.trans (G.one_le ξ)),← Real.rpow_mul
    (zero_le_one.trans (G.one_le ξ))]
  congr 1
  ring

theorem kinetic_raw (u : H G) :
    (fun ξ => (K u).val ξ)=ᵐ[volume] coefficients G s u := by
  filter_upwards [multiplier_ae G (CriticalMetric.symbol (CriticalMetric.kinetic G) q) u]
    with ξ h
  rw [h,kinetic_symbol q,coefficients]

/-- Linear map giving the spectrum of the actual first derivative of
the physical velocity represented by the one-order-higher coordinate. -/
def derivativeLp (i : Fin d) : H G →L[ℝ] CL2 d :=
  ((phaseOp q i).restrictScalars ℝ).comp
    ((FourierTrace.solenoidal G).subtypeL.comp K)

theorem derivativeLp_ae (i : Fin d) (u : H G) :
    (fun ξ => derivativeLp q i u ξ)=ᵐ[volume]
      fun ξ => ((angular q i ξ:ℂ)*Complex.I) • coefficients G (s+1) u ξ := by
  filter_upwards [phaseOp_ae q i (K u).val,kinetic_raw q u] with ξ h hk
  change phaseOp q i (K u).val ξ = _
  rw [h,hk,phase,factor,coefficients,coefficients]
  have hm := zero_lt_one.trans_le (G.one_le ξ)
  have hp : (Real.sqrt (G.m ξ))⁻¹ * G.m ξ^(-s/2)=
      G.m ξ^(-(s+1)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg hm.le,← Real.rpow_add hm]
    congr 1
    ring
  rw [← algebraMap_smul ℂ (G.m ξ^(-s/2)),← algebraMap_smul ℂ (G.m ξ^(-(s+1)/2)),
    smul_smul,smul_smul]
  congr 1
  push_cast
  change (angular q i ξ:ℂ)*(Real.sqrt (G.m ξ):ℂ)⁻¹*Complex.I*
    (G.m ξ^(-s/2):ℝ) = _
  have hp' := congrArg (fun z : ℝ => (z:ℂ)) hp
  push_cast at hp'
  calc
    _ = ((angular q i ξ:ℂ)*Complex.I) *
        ((Real.sqrt (G.m ξ):ℂ)⁻¹*(G.m ξ^(-s/2):ℝ)) := by ring
    _ = _ := by rw [hp']

theorem derivativeLp_hermitian (i : Fin d) (u : H G) :
    ∀ᵐ ξ ∂(volume : Measure X),∀ j : Fin d,
      derivativeLp q i u (-ξ) j=conj (derivativeLp q i u ξ j) := by
  have h := phaseOp_ae q i (K u).val
  have hr := G.reflect_ae h
  filter_upwards [h,hr,(K u).property] with ξ h₁ h₂ hc
  intro j
  change phaseOp q i (K u).val (-ξ) j=conj (phaseOp q i (K u).val ξ j)
  change phaseOp q i (K u).val (-ξ)=phase q i (-ξ) • (K u).val (-ξ) at h₂
  rw [h₂,h₁,PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,phase_reflect q]
  change (conj (phase q i ξ))*((K u).val (-ξ) j)=_
  rw [show (K u).val (-ξ) j=conj ((K u).val ξ j) from hc.1 j,map_mul]

def derivativeRead (i : Fin d) : H G →L[ℝ] E :=
  (inverseReal d).comp (derivativeLp q i)

theorem derivativeRead_fourier (i : Fin d) (u : H G) :
    wholeFourier d (derivativeRead q i u)=derivativeLp q i u :=
  wholeFourier_inverseReal d _ (derivativeLp_hermitian q i u)

theorem derivativeRead_matches (i : Fin d) (u : H G) (v : E)
    (h : Matches q s (J G u) v) :
    (fun ξ => wholeFourier d (derivativeRead q i u) ξ)=ᵐ[volume]
      fun ξ => ((angular q i ξ:ℂ)*Complex.I) • wholeFourier d v ξ := by
  rw [derivativeRead_fourier]
  filter_upwards [derivativeLp_ae q i u,h,adjacent_coefficients G s u]
    with ξ hd hv hj
  rw [hd,hv,hj]

/-- Exact pointwise sum of squared multipliers. This is the native
inhomogeneous viscous factor, not the periodic factor one. -/
theorem phase_sum_sq (ξ : X) :
    (∑ i : Fin d, ‖phase q i ξ‖^2)=(viscous G true).g ξ := by
  have hm := zero_lt_one.trans_le (G.one_le ξ)
  simp only [phase,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,factor,div_pow,Real.sq_sqrt hm.le]
  rw [← Finset.sum_div,angular_sum_sq q]
  rfl

theorem dissipation_density (u : H G) :
    (fun ξ => ∑ i : Fin d,‖derivativeLp q i u ξ‖^2)=ᵐ[volume]
      fun ξ => ‖(CriticalMetric.G G true (K u)).val ξ‖^2 := by
  have ha := ae_all_iff.mpr (fun i : Fin d => phaseOp_ae q i (K u).val)
  filter_upwards [ha,multiplier_ae G (CriticalMetric.gradient G true) (K u)]
    with ξ hi hg
  rw [hg,norm_smul,mul_pow,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have he : (CriticalMetric.gradient G true).g ξ^2=(viscous G true).g ξ :=
    Real.sq_sqrt (div_nonneg (wave_nonneg G true ξ)
      (zero_le_one.trans (G.one_le ξ)))
  rw [he]
  calc
    _ = ∑ i : Fin d,‖phase q i ξ‖^2*‖(K u).val ξ‖^2 := by
      apply Finset.sum_congr rfl
      intro i _
      change ‖phaseOp q i (K u).val ξ‖^2=_
      rw [hi i,norm_smul,mul_pow]
    _ = _ := by rw [← Finset.sum_mul,phase_sum_sq q]

private theorem spectral_norm_sq (u : CL2 d) :
    ‖u‖^2=∫ ξ : X, ‖u ξ‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

/-- Physical Plancherel dissipation, at every high-coordinate slice. -/
theorem derivativeRead_energy (u : H G) :
    (∑ i : Fin d,‖derivativeRead q i u‖^2)=
      ‖CriticalMetric.G G true (K u)‖^2 := by
  calc
    _ = ∑ i : Fin d,‖derivativeLp q i u‖^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← derivativeRead_fourier,wholeFourier_norm]
    _ = ∫ ξ : X,∑ i : Fin d,‖derivativeLp q i u ξ‖^2 := by
      simp_rw [spectral_norm_sq q]
      rw [integral_finsetSum Finset.univ (fun i _ =>
        (Lp.memLp (derivativeLp q i u)).integrable_norm_pow (p:=2) (by decide))]
    _ = ∫ ξ : X, ‖(CriticalMetric.G G true (K u)).val ξ‖^2 :=
      integral_congr_ae (dissipation_density q u)
    _ = _ := (spectral_norm_sq q (CriticalMetric.G G true (K u)).val).symm

/-- The extended physical first-derivative charge is finite before
it is converted to a real dissipation value. -/
theorem gradient_charge_eq (u : H G) (v : E) (h : Matches q s (J G u) v) :
    wholeSq d 2 v=ENNReal.ofReal (‖CriticalMetric.G G true (K u)‖^2) := by
  have hsum : (fun ξ => ∑ i : Fin d,‖derivativeLp q i u ξ‖^2)=ᵐ[volume]
      fun ξ => (2*Real.pi*‖ξ‖)^2*‖wholeFourier d v ξ‖^2 := by
    have hc := ae_all_iff.mpr (fun i : Fin d => derivativeRead_matches q i u v h)
    filter_upwards [hc] with ξ hc
    have eq (i : Fin d) : ‖derivativeLp q i u ξ‖^2 =
        (angular q i ξ)^2*‖wholeFourier d v ξ‖^2 := by
      have hi := hc i
      rw [derivativeRead_fourier] at hi
      rw [hi,norm_smul,mul_pow,norm_mul,Complex.norm_I,mul_one,
        Complex.norm_real,Real.norm_eq_abs,sq_abs]
    simp_rw [eq]
    rw [← Finset.sum_mul,angular_sum_sq q]
    change (1+4*Real.pi^2*‖ξ‖^2-1)*‖wholeFourier d v ξ‖^2=_
    ring
  unfold wholeSq
  calc
    _ = ∫⁻ ξ : X, ENNReal.ofReal (∑ i : Fin d,‖derivativeLp q i u ξ‖^2) :=
      lintegral_congr_ae (hsum.symm.fun_comp ENNReal.ofReal)
    _ = ∫⁻ ξ : X, ENNReal.ofReal (‖(CriticalMetric.G G true (K u)).val ξ‖^2) :=
      lintegral_congr_ae ((dissipation_density q u).fun_comp ENNReal.ofReal)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((Lp.memLp (CriticalMetric.G G true (K u)).val).integrable_norm_pow
          (p:=2) (by decide)) (.of_forall fun _ => sq_nonneg _),
        ← spectral_norm_sq q] <;> rfl

section Time

variable {ν : ℝ} (hν : 0<ν) (x : H G)

/-- On every reached slab, the actual physical trace has the kinetic
balance with its literal homogeneous first-derivative charge.
The stronger weak-gradient identity remains to be constructed. -/
theorem reached_kinetic_balance {T : ℝ} (a : E) (ha : Matches q s x a)
    (reach : CriticalLifetime.Reaches G true B hν x T) :
    let u := physicalTrace q hν x
    let D := fun t => (wholeSq d 2 (u t)).toReal
    (∀ᵐ t ∂volume.restrict (Icc 0 T),wholeSq d 2 (u t)<⊤) ∧
      IntegrableOn D (Icc 0 T) ∧
      ∀ t∈Icc 0 T,‖u t‖^2+2*ν*(∫ r in Icc 0 t,D r)=‖a‖^2 := by
  obtain ⟨hT,z,hi,sol⟩ := reach
  let u := physicalTrace q hν x
  let D := fun t => (wholeSq d 2 (u t)).toReal
  let g := fun t => ‖CriticalMetric.G G true (K (z.val.2.1 t))‖^2
  have hmatch (t : ℝ) (ht : t∈Icc 0 T) :
      Matches q s (CriticalEndpoint.trace G hT z t) (u t) := by
    dsimp only [u]
    rw [trace_on_slab q hν x hT z hi sol ht]
    exact decode_matches q s (by positivity) _
  have hD : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      wholeSq d 2 (u t)=ENNReal.ofReal (g t) := by
    filter_upwards [StokesEvaluation.trace_ae (scale G) hT z,
      ae_restrict_mem measurableSet_Icc] with t he ht
    have h := hmatch t ht
    rw [he] at h
    exact gradient_charge_eq q _ _ h
  have hiG : IntegrableOn g (Icc 0 T) :=
    ((CriticalMetric.G G true).comp_memLp'
      (K.comp_memLp' (Lp.memLp z.val.2.1))).integrable_norm_pow (p:=2) (by decide)
  have eq : D=ᵐ[volume.restrict (Icc 0 T)] g := by
    filter_upwards [hD] with t ht
    change (wholeSq d 2 (u t)).toReal=g t
    rw [ht,ENNReal.toReal_ofReal (sq_nonneg _)]
  have normEq {y : H G} {v : E} (h : Matches q s y v) :
      ‖v‖^2=‖K y‖^2 := by
    have H := kinetic_eq q h
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)] at H
    exact le_antisymm ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp H.le)
      ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp H.ge)
  refine ⟨?_,hiG.congr eq.symm,?_⟩
  · filter_upwards [hD] with t ht
    rw [ht]
    exact ENNReal.ofReal_lt_top
  · intro t ht
    have H := CriticalGraphBudget.kinetic G (CriticalMetric.kinetic G) q true hT z B
      ((CriticalEndpoint.solves_iff G true (-B) hT hν z).mp sol)
      (euclidean_cancel q) t ht
    change ‖K (CriticalEndpoint.trace G hT z t)‖^2+
      2*ν*(∫ r in Icc 0 t,g r)=‖K z.val.1‖^2 at H
    rw [hi,← normEq ha,← normEq (hmatch t ht)] at H
    have e := integral_congr_ae (eq.filter_mono
      (ae_mono (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)))
    change ‖u t‖^2+2*ν*(∫ r in Icc 0 t,D r)=_
    rw [e]
    exact H

end Time

#check @derivativeRead_matches
#check @derivativeRead_energy
#check @gradient_charge_eq
#check @reached_kinetic_balance

end
end AttackOnStokes.Bridges.O6EuclideanDissipation
