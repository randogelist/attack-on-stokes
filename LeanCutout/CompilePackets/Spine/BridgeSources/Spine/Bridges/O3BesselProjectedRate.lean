import Spine.Bridges.O3BesselJetMultipliers
import Spine.Bridges.O3SerrinHolder
import Spine.Bridges.CriticalCanonicalEvolution
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# O3.4: finite-loss projected momentum in native Bessel coordinates

At target order 2m take input order 2(m+d+2). The native projected
tensor obeys a pointwise weighted L²×L² estimate, with an explicit
square-integrable frequency decay. Cauchy-Schwarz uses the exact
Haar reflection-translation. The resulting signed bilinear map is
continuous in the higher normalized Hilbert chart.

This proves a source-level finite-loss rate estimate, not the
time-regularity or physical realization of an arbitrary graph.
No execution or native work-pass is claimed.
-/
namespace AttackOnStokes.Bridges.O3BesselProjectedRate

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal InnerProductSpace Topology
open D3_QFB.EnergyPath O3WeightedCompactCore O3BesselJetMultipliers
open O3SerrinHolder

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev CV (d : ℕ) := FourierTrace.Velocity d

def inputOrder (d m : ℕ) := m+d+2

def wave (d : ℕ) (z : Vec d) : CV d := FluxEnergy.wave z.ofLp

theorem wave_norm (d : ℕ) (z : Vec d) :
    ‖wave d z‖=2*Real.pi*‖z‖ := by
  have H := FluxEnergy.square_wave z.ofLp
  change ‖wave d z‖^2=4*Real.pi^2*∑ i : Fin d,(z i)^2 at H
  rw [← EuclideanSpace.real_norm_sq_eq z] at H
  have H' : ‖wave d z‖^2=(2*Real.pi*‖z‖)^2 := by
    rw [H]
    ring
  have h := congrArg Real.sqrt H'
  simpa only [Real.sqrt_sq (norm_nonneg (wave d z)),
    Real.sqrt_sq (show 0≤2*Real.pi*‖z‖ by positivity)] using h

theorem wave_measurable (d : ℕ) : Measurable (wave d) := by
  unfold wave FluxEnergy.wave
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).measurable.comp
  apply measurable_pi_lambda
  intro i
  exact Complex.continuous_ofReal.measurable.comp
    (measurable_const.mul (PiLp.continuous_apply 2 _ i).measurable)

private theorem wp (d m : ℕ) (z : Vec d) : 0<weight d m z :=
  pow_pos (base_pos d z) _

/-- Bessel weights are submultiplicative up to an explicit factor.
There is no annular cutoff and no loss at zero. -/
theorem base_split (d : ℕ) (z x : Vec d) :
    base d z ≤ 2*base d x*base d (z-x) := by
  have H := norm_add_le x (z-x)
  rw [show x+(z-x)=z by abel] at H
  have hs : ‖z‖^2≤2*‖x‖^2+2*‖z-x‖^2 := by
    have H2 := pow_le_pow_left₀ (norm_nonneg z) H 2
    nlinarith only [H2,sq_nonneg (‖x‖-‖z-x‖)]
  let c : ℝ := 4*Real.pi^2
  have hc : 0≤c := by dsimp [c]; positivity
  change 1+c*‖z‖^2≤2*(1+c*‖x‖^2)*(1+c*‖z-x‖^2)
  nlinarith only [mul_le_mul_of_nonneg_left hs hc,
    mul_nonneg (mul_nonneg hc (sq_nonneg ‖x‖))
      (mul_nonneg hc (sq_nonneg ‖z-x‖))]

/-- A nonsharp finite loss pays for one spatial derivative and a
square-integrable frequency majorant. -/
theorem kernel_bound (d m : ℕ) (z x : Vec d) :
    weight d m z*‖wave d z‖ ≤
      (2:ℝ)^(inputOrder d m)*decay d z*
        weight d (inputOrder d m) x*weight d (inputOrder d m) (z-x) := by
  let M := inputOrder d m
  have h := pow_le_pow_left₀ (base_pos d z).le (base_split d z x) M
  rw [mul_pow,mul_pow] at h
  have h' := mul_le_mul_of_nonneg_left h (decay_bounds d z).1
  have hz : decay d z*base d z^M=base d z^(m+1) := by
    change (base d z^(d+1))⁻¹*base d z^(m+d+2)=base d z^(m+1)
    rw [show m+d+2=(d+1)+(m+1) by omega,pow_add,← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (base_pos d z).ne'),one_mul]
  rw [hz] at h'
  calc
    _ ≤ weight d m z*base d z := mul_le_mul_of_nonneg_left
      (by rw [wave_norm]; exact radial_le_base d z) (wp d m z).le
    _ = base d z^(m+1) := by
      change base d z^m*base d z=base d z^(m+1)
      rw [pow_succ]
    _ ≤ _ := by
      change base d z^(m+1)≤(2:ℝ)^M*decay d z*base d x^M*base d (z-x)^M
      convert h' using 1 <;> ring

/-- Raw coefficients recovered from the normalized high chart. -/
def raw (d m : ℕ) (q : Spectrum d) (x : Vec d) : CV d :=
  (weight d m x)⁻¹ • q x

theorem raw_measurable (d m : ℕ) (q : Spectrum d) : Measurable (raw d m q) :=
  (((base_continuous d).measurable.pow_const m).inv).smul (Lp.stronglyMeasurable q).measurable

theorem raw_norm_cancel (d m : ℕ) (q : Spectrum d) (x : Vec d) :
    weight d m x*‖raw d m q x‖=‖q x‖ := by
  unfold raw
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (wp d m x).le),
    ← mul_assoc,mul_inv_cancel₀ (wp d m x).ne',one_mul]

theorem raw_mem (d m : ℕ) (q : Spectrum d) : MemLp (raw d m q) 2 volume := by
  apply (Lp.memLp q).norm.mono' (raw_measurable d m q).aestronglyMeasurable
  filter_upwards with x
  unfold raw
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (wp d m x).le)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (base_one d x)))

theorem raw_add (d m : ℕ) (q r : Spectrum d) :
    raw d m (q+r)=ᵐ[volume] fun x => raw d m q x+raw d m r x := by
  filter_upwards [Lp.coeFn_add q r] with x h
  simp only [raw,h,smul_add]

theorem raw_smul (d m : ℕ) (c : ℝ) (q : Spectrum d) :
    raw d m (c • q)=ᵐ[volume] fun x => c • raw d m q x := by
  filter_upwards [Lp.coeFn_smul c q] with x h
  simp only [raw,h,smul_comm (weight d m x)⁻¹ c]

def weightedFlux (d m : ℕ) (q r : Spectrum d) (z : Vec d) : CV d :=
  weight d m z • ProjectedTensor.integral volume (wave d)
    (raw d (inputOrder d m) q) (raw d (inputOrder d m) r) z

private theorem reflect_preserving (d : ℕ) (z : Vec d) :
    MeasurePreserving (fun x : Vec d => z-x) volume volume := by
  simpa only [Function.comp_def,sub_eq_add_neg] using
    (measurePreserving_add_left (volume : Measure (Vec d)) z).comp
      (Measure.measurePreserving_neg volume)

/-- The literal projected tensor is bounded by the high chart
norms times the fixed integrable output-frequency envelope. -/
theorem pointwise_bound (d m : ℕ) (q r : Spectrum d) (z : Vec d) :
    ‖weightedFlux d m q r z‖ ≤
      (2:ℝ)^(inputOrder d m)*‖q‖*‖r‖*decay d z := by
  let M := inputOrder d m
  let a := raw d M q
  let b := raw d M r
  let K := (2:ℝ)^M*decay d z
  have hK : 0≤K := mul_nonneg (by positivity) (decay_bounds d z).1
  have hR : MemLp (fun x : Vec d => r (z-x)) 2 volume :=
    (Lp.memLp r).comp_measurePreserving (reflect_preserving d z)
  have read : N volume 2 (fun x : Vec d => r (z-x))=‖r‖ := by
    unfold N
    rw [show (fun x : Vec d => r (z-x))=(fun x => r x) ∘ (fun x => z-x) from rfl,
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable r) (reflect_preserving d z)] <;> rfl
  obtain ⟨int,est⟩ := integral_product volume (Lp.memLp q) hR
  change (∫ x,‖q x‖*‖r (z-x)‖)≤‖q‖*N volume 2 (fun x => r (z-x)) at est
  rw [read] at est
  have intF := (ProjectedTensor.integrable_flux volume
    (raw_mem d M q) (raw_mem d M r) (wave d z) z).const_smul (weight d m z)
  have p (x : Vec d) :
      ‖weight d m z • ProjectedTensor.flux (wave d z) (a x) (b (z-x))‖ ≤
        K*(‖q x‖*‖r (z-x)‖) := by
    rw [norm_smul,Real.norm_of_nonneg (wp d m z).le]
    calc
      _ ≤ weight d m z*(‖wave d z‖*‖a x‖*‖b (z-x)‖) :=
        mul_le_mul_of_nonneg_left (ProjectedTensor.norm_flux _ _ _) (wp d m z).le
      _ = (weight d m z*‖wave d z‖)*(‖a x‖*‖b (z-x)‖) := by ring
      _ ≤ (K*weight d M x*weight d M (z-x))*(‖a x‖*‖b (z-x)‖) :=
        mul_le_mul_of_nonneg_right (kernel_bound d m z x) (by positivity)
      _ = K*(‖q x‖*‖r (z-x)‖) := by
        rw [show (K*weight d M x*weight d M (z-x))*(‖a x‖*‖b (z-x)‖)=
          K*((weight d M x*‖a x‖)*(weight d M (z-x)*‖b (z-x)‖)) by ring,
          raw_norm_cancel,raw_norm_cancel]
  unfold weightedFlux ProjectedTensor.integral
  rw [← integral_smul]
  calc
    _ ≤ ∫ x,‖weight d m z • ProjectedTensor.flux (wave d z) (a x) (b (z-x))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x,K*(‖q x‖*‖r (z-x)‖) :=
      integral_mono_ae intF.norm (int.const_mul K) (.of_forall p)
    _ = K*(∫ x,‖q x‖*‖r (z-x)‖) := integral_const_mul _ _
    _ ≤ K*(‖q‖*‖r‖) := mul_le_mul_of_nonneg_left est hK
    _ = _ := by dsimp [K,M]; ring

theorem weightedFlux_mem (d m : ℕ) (q r : Spectrum d) :
    MemLp (weightedFlux d m q r) 2 volume := by
  have hm := FluxAlgebra.measurable volume (wave_measurable d)
    (raw_measurable d (inputOrder d m) q) (raw_measurable d (inputOrder d m) r)
  apply ((decay_mem_two d).const_mul ((2:ℝ)^(inputOrder d m)*‖q‖*‖r‖)).mono'
    ((((base_continuous d).measurable.pow_const m).smul hm).aestronglyMeasurable)
  exact .of_forall (pointwise_bound d m q r)

def fluxL2 (d m : ℕ) (q r : Spectrum d) : Spectrum d :=
  (weightedFlux_mem d m q r).toLp _

theorem fluxL2_ae (d m : ℕ) (q r : Spectrum d) :
    (fun z => fluxL2 d m q r z)=ᵐ[volume] weightedFlux d m q r :=
  (weightedFlux_mem d m q r).coeFn_toLp

private theorem fluxL2_bound (d m : ℕ) (q r : Spectrum d) :
    ‖fluxL2 d m q r‖≤
      ((2:ℝ)^(inputOrder d m)*N volume 2 (decay d))*‖q‖*‖r‖ := by
  let c := (2:ℝ)^(inputOrder d m)*‖q‖*‖r‖
  have hc : 0≤c := by dsimp [c]; positivity
  have hm := (decay_mem_two d).const_mul c
  have h := eLpNorm_mono_ae_real (μ:=(volume : Measure (Vec d))) (p:=2)
    (.of_forall (pointwise_bound d m q r))
  have h' := ENNReal.toReal_mono hm.eLpNorm_ne_top h
  rw [← Lp.norm_toLp (weightedFlux d m q r) (weightedFlux_mem d m q r)] at h'
  change ‖fluxL2 d m q r‖ ≤ (eLpNorm (c • decay d) 2 volume).toReal at h'
  rw [eLpNorm_const_smul,ENNReal.toReal_mul,toReal_enorm,Real.norm_of_nonneg hc] at h'
  exact h'.trans_eq (by unfold N c; ring)

/-- Continuous bilinear projected convection from the higher native
normalized chart to order 2m. No weak velocity norm occurs here. -/
def convection (d m : ℕ) : Spectrum d →L[ℝ] Spectrum d →L[ℝ] Spectrum d := by
  let M := inputOrder d m
  let A := fluxL2 d m
  have addL (q r p : Spectrum d) : A (q+r) p=A q p+A r p := by
    apply Lp.ext
    filter_upwards [fluxL2_ae d m (q+r) p,fluxL2_ae d m q p,fluxL2_ae d m r p,
      Lp.coeFn_add (A q p) (A r p)] with z h hq hr ha
    change A (q+r) p z=(A q p+A r p) z
    rw [h,ha,hq,hr]
    unfold weightedFlux
    rw [FluxAlgebra.congr_ae volume (wave d) (raw_add d M q r) EventuallyEq.rfl,
      FluxAlgebra.add_left volume (wave d) (raw_mem d M q) (raw_mem d M r)
        (raw_mem d M p),smul_add]
  have addR (q r p : Spectrum d) : A q (r+p)=A q r+A q p := by
    apply Lp.ext
    filter_upwards [fluxL2_ae d m q (r+p),fluxL2_ae d m q r,fluxL2_ae d m q p,
      Lp.coeFn_add (A q r) (A q p)] with z h hr hp ha
    change A q (r+p) z=(A q r+A q p) z
    rw [h,ha,hr,hp]
    unfold weightedFlux
    rw [FluxAlgebra.congr_ae volume (wave d) EventuallyEq.rfl (raw_add d M r p),
      FluxAlgebra.add_right volume (wave d) (raw_mem d M q) (raw_mem d M r)
        (raw_mem d M p),smul_add]
  have smulL (c : ℝ) (q r : Spectrum d) : A (c • q) r=c • A q r := by
    apply Lp.ext
    filter_upwards [fluxL2_ae d m (c • q) r,fluxL2_ae d m q r,Lp.coeFn_smul c (A q r)]
      with z h hq hs
    change A (c • q) r z=(c • A q r) z
    rw [h,hs,hq]
    unfold weightedFlux
    rw [FluxAlgebra.congr_ae volume (wave d) (raw_smul d M c q) EventuallyEq.rfl,
      FluxAlgebra.smul_left volume c,smul_comm (weight d m z) c]
  have smulR (c : ℝ) (q r : Spectrum d) : A q (c • r)=c • A q r := by
    apply Lp.ext
    filter_upwards [fluxL2_ae d m q (c • r),fluxL2_ae d m q r,Lp.coeFn_smul c (A q r)]
      with z h hr hs
    change A q (c • r) z=(c • A q r) z
    rw [h,hs,hr]
    unfold weightedFlux
    rw [FluxAlgebra.congr_ae volume (wave d) EventuallyEq.rfl (raw_smul d M c r),
      FluxAlgebra.smul_right volume c,smul_comm (weight d m z) c]
  let L : Spectrum d →ₗ[ℝ] Spectrum d →ₗ[ℝ] Spectrum d :=
    LinearMap.mk₂ ℝ A addL smulL addR smulR
  exact L.mkContinuous₂ _ (fluxL2_bound d m)

theorem convection_ae (d m : ℕ) (q r : Spectrum d) :
    (fun z => convection d m q r z)=ᵐ[volume] weightedFlux d m q r :=
  fluxL2_ae d m q r

#check @kernel_bound
#check @pointwise_bound
#check @convection_ae
end
end AttackOnStokes.Bridges.O3BesselProjectedRate
