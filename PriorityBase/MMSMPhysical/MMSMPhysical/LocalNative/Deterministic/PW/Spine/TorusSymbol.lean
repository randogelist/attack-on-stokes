import Mathlib.Tactic.LinearCombination
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.TorusPoisson
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.TorusForce
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
Static torus equation. The only pressure coefficient below is the actual
multiplier of the physical products. No time curve occurs in TorusSymbol.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set
open scoped ENNReal Interval ContDiff Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open CXCore CXCore.HeatKernel Band
open AttackOnStokes.Bridges.D2_TORUS TorusPolarization
variable {d : ℕ}

namespace TorusSymbolProof

def tensor (u : Physical.Field d) (k : Mode d) (i j : Fin d) : ℂ :=
  UnitAddTorus.mFourierCoeff (fun x => ((u x i * u x j : ℝ) : ℂ)) k

def pressureMode (u : Physical.Field d) (k : Mode d) : ℂ :=
  -∑ i : Fin d, ∑ j : Fin d, pressureMultiplier k i j * tensor u k i j

theorem modes_summable (hd : 2 ≤ d) {z : (lattice d).X} (hz : z ∈ (lattice d).smoothCore) :
    Summable (fun k => ‖pressureMode (torusVelocity z) k‖) := by
  let x := (0 : Periodic.Space d)
  let y := Translation.op (TP d hd) (fun j => x j) ((lattice d).higher (d+1) z)
  have hs : Summable (fun k : Mode d => evaluate y y (modePair k)) :=
    (evaluate y y).summable (mode_summable d)
  apply hs.norm.congr
  intro k
  have heq : evaluate y y (modePair k) =
      UnitAddTorus.mFourier k (Periodic.quotientPoint x) * pressureMode (torusVelocity z) k :=
    mode_spec hd hz x k
  change ‖evaluate y y (modePair k)‖ = _
  rw [heq,norm_mul]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod,
    fourier_apply, Circle.norm_coe, Finset.prod_const_one, one_mul]

theorem modes_real (u : Physical.Field d) (k : Mode d) :
    pressureMode u (-k) = star (pressureMode u k) := by
  have he (i j : Fin d) : tensor u (-k) i j = star (tensor u k i j) := by
    unfold tensor UnitAddTorus.mFourierCoeff
    simp only [neg_neg,smul_eq_mul,Complex.star_def]
    rw [←integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    simp [UnitAddTorus.mFourier_neg]
  have hm (i j : Fin d) : pressureMultiplier (-k) i j = star (pressureMultiplier k i j) := by
    simp [pressureMultiplier, latticeSq, Complex.star_def]
  simp only [pressureMode,hm,he,Complex.star_def,map_neg,map_sum,map_mul]

theorem pressure_coeff (hd : 2 ≤ d) {z : (lattice d).X} (hz : z ∈ (lattice d).smoothCore)
    (k : Mode d) :
    TorusPoisson.coeff (torusPressure (torusVelocity z)) k = pressureMode (torusVelocity z) k := by
  let b := pressureMode (torusVelocity z)
  have hb : Summable (fun r => ‖b r‖) := modes_summable hd hz
  have he : (fun x => (torusPressure (torusVelocity z) x : ℂ)) =
      ⇑(AttackOnStokes.Bridges.D2_TORUS.wave b) := by
    funext x
    apply Eq.trans _ (wave_real hb (modes_real _) x)
    exact congrArg (fun z : ℂ => (z.re : ℂ)) (wave_apply hb x).symm
  unfold TorusPoisson.coeff
  rw [he]
  exact coefficient_wave hb k

/-- Differentiate the scalar lift along the coordinate line. -/
theorem along {f : Periodic.Torus d → ℝ} (hf : TorusPoisson.Smooth f)
    (j : Fin d) (x : Fin d → ℝ) :
    HasDerivAt (fun r : ℝ => f (Function.update (TorusPoisson.point x) j
      (TorusPoisson.point x j + (r : UnitAddCircle))))
      (fderiv ℝ (fun y => f (TorusPoisson.point y)) x (Pi.single j 1)) 0 := by
  let v : Fin d → ℝ := Pi.single j 1
  have hl : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have he (r : ℝ) : TorusPoisson.point (x + r • v) = Function.update (TorusPoisson.point x)
      j (TorusPoisson.point x j + (r : UnitAddCircle)) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [v,TorusPoisson.point,TorusDerivative.point]
    · simp [v,TorusPoisson.point,TorusDerivative.point,Pi.single_eq_of_ne hi,Function.update_of_ne hi]
  simp_rw [← he]
  unfold TorusPoisson.Smooth at hf
  exact (hf.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)

theorem partial_cont {f : Periodic.Torus d → ℝ} (hf : TorusPoisson.Smooth f) (j : Fin d) :
    Continuous (Periodic.coordinateDerivative f j) := by
  apply TorusDerivative.descend
  change Continuous (fun x : Fin d → ℝ => Periodic.coordinateDerivative f j (TorusPoisson.point x))
  have he (x : Fin d → ℝ) : Periodic.coordinateDerivative f j (TorusPoisson.point x) =
      fderiv ℝ (fun y => f (TorusPoisson.point y)) x (Pi.single j 1) := (along hf j x).deriv
  simp_rw [he]
  unfold TorusPoisson.Smooth at hf
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const

def gradMap {f : Periodic.Torus d → ℝ} (hf : TorusPoisson.Smooth f) (i : Fin d) :
    C(Periodic.Torus d, ℂ) :=
  ⟨fun x => (Periodic.coordinateDerivative f i x : ℂ),
    Complex.continuous_ofReal.comp (partial_cont hf i)⟩

theorem grad_coeff {f : Periodic.Torus d → ℝ} (hf : TorusPoisson.Smooth f)
    (i : Fin d) (k : Mode d) :
    haarCoefficient k (gradMap hf i) =
      (2 * (Real.pi : ℂ) * Complex.I) * (k i : ℂ) * TorusPoisson.coeff f k := by
  rw [haarCoefficient_eq]
  change UnitAddTorus.mFourierCoeff (fun x => (Periodic.coordinateDerivative f i x : ℂ)) k = _
  rw [DimensionInitial.coefficient_coordinateDerivative f hf i k]
  unfold TorusPoisson.coeff
  push_cast
  ring

theorem zero_map (F : C(Periodic.Torus d, ℂ)) (h : ∀ k, haarCoefficient k F = 0) :
    F = 0 := by
  have he : UnitAddTorus.mFourierCoeff F = 0 :=
    funext fun k => (haarCoefficient_eq k F).symm.trans (h k)
  have hs : Summable (UnitAddTorus.mFourierCoeff F) := by
    rw [he]
    exact summable_zero
  ext x : 1
  have hh := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs x).tsum_eq
  exact (show (0 : ℂ) = F x by simpa [he] using hh).symm

end TorusSymbolProof

open TorusSymbolProof

def TorusSymbol (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity) : Prop :=
  ∀ z : (lattice d).X, ∀ hz : z ∈ (lattice d).smoothCore, ∀ w ∈ (lattice d).smoothCore,
    twice (lattice d) w = timeRHS (TP d hd) ν z →
    ∀ (k : Mode d) (i : Fin d),
      Physical.coeff (torusVelocity w) k i +
        haarCoefficient k (physicalConvection (torusTransform d z hz).1 i) +
        (2 * (Real.pi : ℂ) * Complex.I) * (k i : ℂ) * pressureMode (torusVelocity z) k =
      (ν.val : ℂ) * haarCoefficient k (lapMap ⟨torusVelocity z,(torusTransform d z hz).1⟩ i)

theorem torusForce_of_symbol (hd : 2 ≤ d) (ν : MMSM.RealViscosity)
    (h : TorusSymbol d hd ν) : TorusForce d hd ν := by
  intro z hz w hw he x i
  have hu := (torusTransform d z hz).1
  have hv := (torusTransform d w hw).1
  let a : physicalSpace d := ⟨torusVelocity z,hu⟩
  have hp : TorusPoisson.Smooth (torusPressure (torusVelocity z)) :=
    TorusPoisson.of_lift (pressure_smooth_lift hd hz)
  let F := componentMap hv i + physicalConvection hu i + gradMap hp i -
    (ν.val : ℂ) • lapMap a i
  have hf : F = 0 := by
    apply zero_map
    intro k
    have hc : haarCoefficient k (componentMap hv i) = Physical.coeff (torusVelocity w) k i :=
      haarCoefficient_eq _ _
    unfold F
    rw [map_sub,map_add,map_add,map_smul,hc,grad_coeff,pressure_coeff hd hz]
    exact sub_eq_zero.mpr (h z hz w hw he k i)
  have hx := congrArg (fun G : C(Periodic.Torus d, ℂ) => G x) hf
  change (torusVelocity w x i : ℂ) + physicalConvection hu i x +
    (Periodic.coordinateDerivative (torusPressure (torusVelocity z)) i x : ℂ) -
    (ν.val : ℂ) * lapMap a i x = 0 at hx
  rw [convection_eq hu,lapMap_eq] at hx
  have hx' := sub_eq_zero.mp hx
  dsimp only [a] at hx'
  exact_mod_cast hx'

namespace TorusSymbolProof

open TorusEvaluation
local notation "ω₀" => (2 * (Real.pi : ℂ))
local notation "W₀" => MMSMPhysical.LocalNative.Deterministic.wave

def current (v : Physical.Field d) (k : Mode d) (i : Fin d) : ℂ :=
  ∑ j : Fin d, (k j : ℂ) * tensor v k j i

theorem current_series {z : (lattice d).X} (hz : z ∈ (lattice d).smoothCore)
    (k : Mode d) (i : Fin d) :
    current (torusVelocity z) k i =
      ∑' p : Mode d, (∑ j, (k j : ℂ) * coefficients (lattice d) z p j) *
        coefficients (lattice d) z (k-p) i := by
  let c := coefficients (lattice d) z
  have ha (j : Fin d) : Summable (fun p => ‖c p j‖) := by
    simpa [Primes.weight] using TorusOrders.moments hz 0 j
  have hs (j : Fin d) : Summable (fun p : Mode d => c p j * c (k-p) i) := by
    apply Summable.of_norm_bounded ((ha j).mul_right (∑' r, ‖c r i‖))
    intro p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((ha i).le_tsum (k-p)
      (fun r _ => norm_nonneg _)) (norm_nonneg _)
  unfold current tensor
  simp_rw [product_modes hz, ←tsum_mul_left]
  rw [←Summable.tsum_finsetSum (fun j (_ : j ∈ Finset.univ) => (hs j).mul_left (k j : ℂ))]
  apply tsum_congr
  intro p
  simp only [c, Finset.sum_mul, mul_assoc]

/-- The derivative in the native prime transport is taken at k-p.
Transversality at p changes the multiplier to k. -/
theorem convection {z : (lattice d).X} (hz : z ∈ (lattice d).smoothCore)
    (k : Mode d) (i : Fin d) :
    haarCoefficient k (physicalConvection (torusTransform d z hz).1 i) =
      ω₀ * Complex.I * current (torusVelocity z) k i := by
  let P := AttackOnStokes.Bridges.DomainFrechetIsomorphism.coordinatePrimes d
  have hc : Physical.coeff (torusVelocity z) =
      fun l j => coefficients (lattice d) z l j := reconstructed_coeff (TorusOrders.constraint hz)
  rw [haarCoefficient_eq, prime_transport P, P.convolution_reindex, hc,
    Primes.convolution, current_series hz]
  apply congrArg (fun x : ℂ => ω₀ * Complex.I * x)
  apply tsum_congr
  intro p
  have h : (∑ j, (p j : ℂ) * coefficients (lattice d) z p j) = 0 :=
    (TorusOrders.constraint hz).2.2.2 p
  have term (j : Fin d) : coefficients (lattice d) z p j * ((k j - p j : ℤ) : ℂ) =
      (k j : ℂ) * coefficients (lattice d) z p j -
        (p j : ℂ) * coefficients (lattice d) z p j := by
    rw [Int.cast_sub]
    ring
  simp only [term, Finset.sum_sub_distrib, h, sub_zero]

theorem input (hd : 2 ≤ d) (z : (lattice d).X) (p : Mode d) :
    inputWeight d (lattice d).bessel p • ((lattice d).half z).val p =
      coefficients (lattice d) z p := by
  have hh := Measure.ae_count_iff.mp ((lattice d).half_ae z) p
  rw [hh, smul_smul, coefficients, inputWeight]
  let b := (lattice d).bessel p
  have hb : 0 < b := (lattice d).bessel_pos p
  have e : Real.sqrt (b ^ d) = Real.sqrt (b ^ (d-1)) * Real.sqrt b := by
    rw [←Real.sqrt_mul (pow_nonneg hb.le _), ←pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  change ((Real.sqrt (b ^ (d-1)))⁻¹ * Real.sqrt (b⁻¹)) • z.val p =
    (Real.sqrt (b ^ d))⁻¹ • z.val p
  rw [e, Real.sqrt_inv, mul_inv_rev, mul_comm (Real.sqrt b)⁻¹]

def transportSum (z : (lattice d).X) (k : Mode d) : Fiber d :=
  ∫ p, productTransport (lattice d) (lattice d).bessel (lattice d).bessel
    ((lattice d).half z) ((lattice d).half z) k p ∂Measure.count

theorem angular_frequency (k : Mode d) (j : Fin d) :
    ((lattice d).k k j : ℂ) = ω₀ * (k j : ℂ) := by
  change (((2 * Real.pi * (k j : ℝ)) : ℝ) : ℂ) = _
  push_cast <;> rfl

theorem transport_sum (hd : 2 ≤ d) {z : (lattice d).X} (hz : z ∈ (lattice d).smoothCore)
    (k : Mode d) (i : Fin d) :
    transportSum z k i = ω₀ * Complex.I * current (torusVelocity z) k i := by
  let g := productTransport (lattice d) (lattice d).bessel (lattice d).bessel
    ((lattice d).half z) ((lattice d).half z) k
  have hi : Integrable g Measure.count :=
    Measure.ae_count_iff.mp ((TP d hd).graphCase.integrable
      ((lattice d).half z) ((lattice d).half z)) k
  let L : Fiber d →L[ℂ] ℂ := EuclideanSpace.proj i
  have hg : transportSum z k i = ∫ p, L (g p) ∂Measure.count :=
    (L.integral_comp_comm hi).symm
  rw [hg, integral_countable (L.integrable_comp hi), current_series hz, ←tsum_mul_left]
  apply tsum_congr
  intro p
  have hp : (Measure.count : Measure (Mode d)).real {p} = 1 := by simp [measureReal_def]
  rw [hp,one_smul]
  change g p i = _
  unfold g productTransport
  rw [input hd z p, input hd z (k-p), wave_dot, PiLp.smul_apply, smul_eq_mul]
  simp only [angular_frequency, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem radius (k : Mode d) :
    (((lattice d).ρ k ^ 2 : ℝ) : ℂ) = ω₀ ^ 2 * ((latticeSq k : ℝ) : ℂ) := by
  have hn : 0 ≤ latticeSq k := Finset.sum_nonneg fun j _ => sq_nonneg (k j)
  have hp : 0 ≤ (latticeSq k : ℝ) := by exact_mod_cast hn
  change (((2 * Real.pi * Real.sqrt (latticeSq k : ℝ)) ^ 2 : ℝ) : ℂ) = _
  rw [mul_pow,Real.sq_sqrt hp, Complex.ofReal_mul, Complex.ofReal_pow]
  push_cast <;> rfl

theorem projected (hd : 2 ≤ d) {z : (lattice d).X} (hz : z ∈ (lattice d).smoothCore)
    (k : Mode d) (i : Fin d) :
    productProjection (W₀ (lattice d) k) (transportSum z k) i =
      haarCoefficient k (physicalConvection (torusTransform d z hz).1 i) +
        ω₀ * Complex.I * (k i : ℂ) * pressureMode (torusVelocity z) k := by
  have hω : ω₀ ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have he : ⟪W₀ (lattice d) k, transportSum z k⟫_ℂ /
      ((‖W₀ (lattice d) k‖ ^ 2 : ℝ) : ℂ) = -Complex.I * pressureMode (torusVelocity z) k := by
    rw [wave_dot, (TP d hd).radius, radius, pressureMode, neg_mul_neg, Finset.sum_comm]
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [angular_frequency,transport_sum hd hz,current,Finset.mul_sum,Finset.mul_sum,
      Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show ω₀ * (k l : ℂ) * (ω₀ * Complex.I * ((k j : ℂ) * tensor (torusVelocity z) k j l)) =
      ω₀ ^ 2 * (Complex.I * ((k j : ℂ) * (k l : ℂ)) * tensor (torusVelocity z) k j l) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hω)]
    unfold pressureMultiplier
    simp only [div_eq_mul_inv]
    ring
  have hk : W₀ (lattice d) k i = ω₀ * (k i : ℂ) := angular_frequency k i
  rw [productProjection_formula,he,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,hk,
    transport_sum hd hz,convection hz]
  ring

theorem lap_coeff_native (a : physicalSpace d) (i : Fin d) (k : Mode d) :
    haarCoefficient k (lapMap a i) =
      -(((lattice d).ρ k ^ 2 : ℝ) : ℂ) * Physical.coeff a.val k i := by
  have hr : (((lattice d).ρ k ^ 2 : ℝ) : ℂ) =
      4 * (Real.pi : ℂ)^2 * (Primes.squaredRadius k : ℂ) := by
    have hs : (latticeSq k : ℝ) = Primes.squaredRadius k := by
      simp [latticeSq, Primes.squaredRadius]
    rw [radius, hs]
    ring
  rw [hr,lapMap,map_sum]
  simp only [haarCoefficient_eq,coefficient_jetMap,←Finset.sum_mul]
  congr 1
  unfold Primes.squaredRadius
  push_cast
  rw [Finset.mul_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [AttackOnStokes.Bridges.D2_TORUS.multiplier, PhysicalFourierSynthesis.derivativeSymbol]
  ring_nf
  simp

/-- All three terms have precisely this common positive weight, even
at the zero mode. -/
theorem output (hd : 2 ≤ d) (k : Mode d) :
    outputWeight d (lattice d).bessel k =
      ((lattice d).bessel k)⁻¹ ^ 2 * Real.sqrt ((lattice d).bessel k ^ d) := by
  let b := (lattice d).bessel k
  have hb : 0 < b := (lattice d).bessel_pos k
  have e : Real.sqrt (b ^ d) = Real.sqrt (b ^ (d-2)) * b := by
    calc
      _ = Real.sqrt (b ^ (d-2) * b ^ 2) := by rw [←pow_add,Nat.sub_add_cancel hd]
      _ = _ := by rw [Real.sqrt_mul (pow_nonneg hb.le _),Real.sqrt_sq hb.le]
  change Real.sqrt (b ^ (d-2)) / b = b⁻¹ ^ 2 * Real.sqrt (b ^ d)
  rw [e]
  field_simp <;> ring

theorem lower_coord (hd : 2 ≤ d) (k : Mode d) (i : Fin d)
    {z : (lattice d).X} (hz : z ∈ (lattice d).smoothCore) :
    coordinate k i (twice (lattice d) z) =
      outputWeight d (lattice d).bessel k • Physical.coeff (torusVelocity z) k i := by
  have hc : Physical.coeff (torusVelocity z) k i = coefficients (lattice d) z k i :=
    congrFun (congrFun (reconstructed_coeff (TorusOrders.constraint hz)) k) i
  have he : (twice (lattice d) z).val k = ((lattice d).bessel k)⁻¹ ^ 2 • z.val k :=
    Measure.ae_count_iff.mp (Orbit.lowerN_ae (M := lattice d) 2 z) k
  change (twice (lattice d) z).val k i = _
  rw [hc,he,coefficients,PiLp.smul_apply,PiLp.smul_apply,output hd,smul_smul,mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (pow_pos ((lattice d).bessel_pos k) d)).ne',mul_one]

theorem diffusion_coord (hd : 2 ≤ d) (k : Mode d) (i : Fin d)
    {z : (lattice d).X} (hz : z ∈ (lattice d).smoothCore) :
    coordinate k i (z - twice (lattice d) z) =
      (lattice d).ρ k ^ 2 • (outputWeight d (lattice d).bessel k •
        Physical.coeff (torusVelocity z) k i) := by
  rw [map_sub, ←lower_coord hd k i hz]
  have he : (twice (lattice d) z).val k = ((lattice d).bessel k)⁻¹ ^ 2 • z.val k :=
    Measure.ae_count_iff.mp (Orbit.lowerN_ae (M := lattice d) 2 z) k
  change z.val k i - (twice (lattice d) z).val k i =
    (lattice d).ρ k ^ 2 • (twice (lattice d) z).val k i
  have hb : (lattice d).bessel k ^ 2 = 1 + (lattice d).ρ k ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hs : 1 - ((lattice d).bessel k)⁻¹ ^ 2 =
      (lattice d).ρ k ^ 2 * ((lattice d).bessel k)⁻¹ ^ 2 := by
    rw [inv_pow,hb]
    have hn : 0 < 1 + (lattice d).ρ k ^ 2 := by positivity
    field_simp <;> ring
  rw [he, PiLp.smul_apply, smul_smul, ←hs,sub_smul,one_smul]

theorem flux_coord (hd : 2 ≤ d) (z : (lattice d).X) (k : Mode d) (i : Fin d) :
    coordinate k i (graphFlux (TP d hd) ((lattice d).half z) ((lattice d).half z)) =
      outputWeight d (lattice d).bessel k •
        productProjection (W₀ (lattice d) k) (transportSum z k) i := by
  have hg := Measure.ae_count_iff.mp (graphFlux_ae (TP d hd)
    ((lattice d).half z) ((lattice d).half z)) k
  change (graphFlux (TP d hd) ((lattice d).half z) ((lattice d).half z)).val k i = _
  rw [hg, productCoeff, PiLp.smul_apply] <;> rfl

end TorusSymbolProof

/-- The actual ordered product, with the native Bessel weights, yields
the signed periodic equation at each lattice point. -/
theorem native_torusSymbol (hd : 2 ≤ d) (ν : MMSM.RealViscosity) : TorusSymbol d hd ν := by
  intro z hz w hw he k i
  have hc := congrArg (TorusEvaluation.coordinate k i) he
  rw [timeRHS, map_sub, map_smul, lower_coord hd k i hw, diffusion_coord hd k i hz,
    flux_coord hd] at hc
  simp only [Complex.real_smul, Complex.ofReal_neg] at hc
  have hs : outputWeight d (lattice d).bessel k ≠ 0 :=
    div_ne_zero (Real.sqrt_pos.mpr (pow_pos ((lattice d).bessel_pos k) (d-2))).ne'
      ((lattice d).bessel_pos k).ne'
  rw [add_assoc, ←projected hd hz, lap_coeff_native]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs)
  dsimp only
  linear_combination hc

theorem native_torusForce (hd : 2 ≤ d) (ν : MMSM.RealViscosity) : TorusForce d hd ν :=
  torusForce_of_symbol hd ν (native_torusSymbol hd ν)

end MMSMPhysical.LocalNative.Deterministic.PW
end
