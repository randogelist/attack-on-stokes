import Mathlib.Tactic.LinearCombination
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.RawProduct
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Orbit

/-!
Static force law in the angular chart. The graph product is integrated
against the native angular measure. Its pullback by k ↦ 2πk is precisely
the convolution of the two cycle-frequency coefficients.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology InnerProductSpace FourierTransform Real
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 100000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open CXCore PressureSpatial
variable {d : ℕ}

namespace AngularSymbolProof
local notation "X" => Euclidean.Space d
local notation "τ₀" => (2 * π : ℝ)

def integrand (z : (angular d).X) (q : X) : X → Fiber d :=
  productTransport (angular d) (angular d).bessel (angular d).bessel
    ((angular d).half z) ((angular d).half z) q

def total (z : (angular d).X) (q : X) : Fiber d :=
  ∫ p, integrand z q p ∂(angular d).μ

theorem input_half (hd : 2 ≤ d) (z : (angular d).X) :
    ∀ᵐ s : X ∂volume,
      inputWeight d (angular d).bessel (τ₀ • s) • ((angular d).half z).val (τ₀ • s) =
        coefficients (angular d) z (τ₀ • s) := by
  filter_upwards [(Cycles.toAngular d).quasiMeasurePreserving.ae
    ((angular d).half_ae z)] with s hh
  let b := (angular d).bessel (τ₀ • s)
  have hb : 0 < b := (angular d).bessel_pos _
  have e : Real.sqrt (b ^ d) = Real.sqrt (b ^ (d-1)) * Real.sqrt b := by
    rw [←Real.sqrt_mul (pow_nonneg hb.le _), ←pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  change ((angular d).half z).val (τ₀ • s) = Real.sqrt (b⁻¹) • z.val (τ₀ • s) at hh
  rw [hh, smul_smul]
  change ((Real.sqrt (b ^ (d-1)))⁻¹ * Real.sqrt (b⁻¹)) • z.val (τ₀ • s) =
    (Real.sqrt (b ^ d))⁻¹ • z.val (τ₀ • s)
  rw [e, Real.sqrt_inv, mul_inv_rev, mul_comm (Real.sqrt b)⁻¹]

theorem frequency (k : X) (j : Fin d) :
    ((angular d).k (τ₀ • k) j : ℂ) = (τ₀ : ℂ) * (k j : ℂ) := by
  change (((τ₀ • k) j : ℝ) : ℂ) = _
  rw [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]

theorem derivative (f : X → ℂ) (k : X) (j : Fin d) :
    symbol (Euclidean.basis j) f k = ((τ₀ : ℂ) * (k j : ℂ) * Complex.I) * f k := by
  simp only [symbol, Euclidean.basis, EuclideanSpace.inner_single_left, map_one,
    one_mul, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]

theorem pullback (z : (angular d).X) (k : X)
    (hi : Integrable (integrand z (τ₀ • k)) (angular d).μ) (i : Fin d) :
    total z (τ₀ • k) i = ∫ s : X, integrand z (τ₀ • k) (τ₀ • s) i := by
  let L : Fiber d →L[ℂ] ℂ := EuclideanSpace.proj i
  let g (p : X) := L (integrand z (τ₀ • k) p)
  have hm : AEStronglyMeasurable g (Measure.map (fun p : X => τ₀ • p) volume) := by
    rw [(Cycles.toAngular d).map_eq]
    exact (L.integrable_comp hi).aestronglyMeasurable
  calc
    _ = ∫ p, g p ∂(angular d).μ := (L.integral_comp_comm hi).symm
    _ = ∫ p, g p ∂Measure.map (fun p : X => τ₀ • p) volume := by
      rw [(Cycles.toAngular d).map_eq]
    _ = _ := integral_map (Cycles.toAngular d).measurable.aemeasurable hm

theorem total_eq (hd : 2 ≤ d) {z : (angular d).X} (hz : z ∈ (angular d).smoothCore)
    (k : X) (hi : Integrable (integrand z (τ₀ • k)) (angular d).μ) (i : Fin d) :
    total z (τ₀ • k) i =
      ∑ j : Fin d, symbol (Euclidean.basis j) (pairMode (wholeVelocity z) j i) k := by
  let c (j : Fin d) := (τ₀ : ℂ) * (k j : ℂ) * Complex.I
  have ha (j : Fin d) : symbol (Euclidean.basis j) (pairMode (wholeVelocity z) j i) k =
      ∫ s, c j * (Cycles.raw z j s * Cycles.raw z i (k-s)) := by
    rw [derivative,raw_product hd hz,integral_const_mul] <;> rfl
  rw [pullback z k hi i]
  simp_rw [ha]
  rw [←integral_finsetSum Finset.univ (fun j _ => (raw_integrable z j i k).const_mul (c j))]
  apply integral_congr_ae
  filter_upwards [input_half hd z,
    (reflect_preserving k).quasiMeasurePreserving.ae (input_half hd z)] with s h₁ h₂
  change inputWeight d (angular d).bessel (τ₀ • (k-s)) •
    ((angular d).half z).val (τ₀ • (k-s)) = coefficients (angular d) z (τ₀ • (k-s)) at h₂
  rw [integrand, productTransport, ←smul_sub, h₁, h₂, wave_dot, PiLp.smul_apply, smul_eq_mul]
  simp only [frequency, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold c Cycles.raw
  ring

theorem radius (k : X) :
    (((angular d).ρ (τ₀ • k) ^ 2 : ℝ) : ℂ) = (τ₀ : ℂ) ^ 2 * ((‖k‖ ^ 2 : ℝ) : ℂ) := by
  change ((‖τ₀ • k‖ ^ 2 : ℝ) : ℂ) = _
  rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,Complex.ofReal_mul,Complex.ofReal_pow]

/-- No cancellation of the frequency norm is needed. The formula uses
the same division convention as pressureModes at the origin. -/
theorem projection (hd : 2 ≤ d) {z : (angular d).X} (hz : z ∈ (angular d).smoothCore)
    (k : X) (hi : Integrable (integrand z (τ₀ • k)) (angular d).μ) (i : Fin d) :
    productProjection (wave (angular d) (τ₀ • k)) (total z (τ₀ • k)) i =
      (∑ j, symbol (Euclidean.basis j) (pairMode (wholeVelocity z) j i) k) +
        symbol (Euclidean.basis i) (pressureModes (wholeVelocity z)) k := by
  have hτ : (τ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have he : ⟪wave (angular d) (τ₀ • k), total z (τ₀ • k)⟫_ℂ /
      ((‖wave (angular d) (τ₀ • k)‖ ^ 2 : ℝ) : ℂ) =
      -Complex.I * pressureModes (wholeVelocity z) k := by
    rw [wave_dot, (WP d hd).radius, radius, pressureModes, neg_mul_neg, Finset.sum_comm]
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [frequency, total_eq hd hz k hi, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [derivative]
    let t := pairMode (wholeVelocity z) j l k
    change ((τ₀ : ℂ) * (k l : ℂ) * (((τ₀ : ℂ) * (k j : ℂ) * Complex.I) * t)) /
      ((τ₀ : ℂ) ^ 2 * ((‖k‖ ^ 2 : ℝ) : ℂ)) =
      Complex.I * ((k j : ℂ) * (k l : ℂ) / ((‖k‖ ^ 2 : ℝ) : ℂ) * t)
    rw [show (τ₀ : ℂ) * (k l : ℂ) * (((τ₀ : ℂ) * (k j : ℂ) * Complex.I) * t) =
      (τ₀ : ℂ) ^ 2 * (Complex.I * ((k j : ℂ) * (k l : ℂ)) * t) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hτ)]
    simp only [div_eq_mul_inv]
    ring
  have hk : wave (angular d) (τ₀ • k) i = (τ₀ : ℂ) * (k i : ℂ) := frequency k i
  rw [productProjection_formula,he,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,hk,
    total_eq hd hz k hi,derivative (pressureModes (wholeVelocity z))]
  ring

theorem laplace (f : X → ℂ) (k : X) :
    (∑ j, symbol (Euclidean.basis j) (symbol (Euclidean.basis j) f) k) =
      -(((angular d).ρ (τ₀ • k) ^ 2 : ℝ) : ℂ) * f k := by
  have hs : ((‖k‖ ^ 2 : ℝ) : ℂ) = ∑ j, (k j : ℂ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [radius,hs,Finset.mul_sum,←Finset.sum_neg_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [derivative,derivative]
  calc
    _ = ((τ₀ : ℂ) ^ 2 * (k j : ℂ) ^ 2) * Complex.I ^ 2 * f k := by ring
    _ = _ := by rw [Complex.I_sq]; ring

theorem scale (hd : 2 ≤ d) (q : X) :
    outputWeight d (angular d).bessel q =
      ((angular d).bessel q)⁻¹ ^ 2 * Real.sqrt ((angular d).bessel q ^ d) := by
  let b := (angular d).bessel q
  have hb : 0 < b := (angular d).bessel_pos q
  have e : Real.sqrt (b ^ d) = Real.sqrt (b ^ (d-2)) * b := by
    calc
      _ = Real.sqrt (b ^ (d-2) * b ^ 2) := by rw [←pow_add,Nat.sub_add_cancel hd]
      _ = _ := by rw [Real.sqrt_mul (pow_nonneg hb.le _),Real.sqrt_sq hb.le]
  change Real.sqrt (b ^ (d-2)) / b = b⁻¹ ^ 2 * Real.sqrt (b ^ d)
  rw [e]
  field_simp <;> ring

theorem lower (hd : 2 ≤ d) (z : (angular d).X) :
    ∀ᵐ q ∂(angular d).μ, (twice (angular d) z).val q =
      outputWeight d (angular d).bessel q • coefficients (angular d) z q := by
  filter_upwards [Orbit.lowerN_ae (M := angular d) 2 z] with q h
  change (twice (angular d) z).val q = ((angular d).bessel q)⁻¹ ^ 2 • z.val q at h
  rw [h,scale hd,coefficients,smul_smul,mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (pow_pos ((angular d).bessel_pos q) d)).ne',mul_one]

theorem diffusion (hd : 2 ≤ d) (z : (angular d).X) :
    ∀ᵐ q ∂(angular d).μ, (z.val - (twice (angular d) z).val) q =
      (angular d).ρ q ^ 2 • (outputWeight d (angular d).bessel q •
        coefficients (angular d) z q) := by
  filter_upwards [Lp.coeFn_sub z.val (twice (angular d) z).val,lower hd z,
    Orbit.lowerN_ae (M := angular d) 2 z] with q hs hl he
  change (twice (angular d) z).val q = ((angular d).bessel q)⁻¹ ^ 2 • z.val q at he
  have hb : (angular d).bessel q ^ 2 = 1 + (angular d).ρ q ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hc : 1 - ((angular d).bessel q)⁻¹ ^ 2 =
      (angular d).ρ q ^ 2 * ((angular d).bessel q)⁻¹ ^ 2 := by
    rw [inv_pow,hb]
    have hn : 0 < 1 + (angular d).ρ q ^ 2 := by positivity
    field_simp <;> ring
  rw [hs, Pi.sub_apply, ←hl, he, smul_smul, ←hc,sub_smul,one_smul]

/-- First remove the common chart weight in the original measure, before
any change of variables. This argument uses only the native rate equation. -/
theorem balance (hd : 2 ≤ d) (ν : MMSM.RealViscosity) {z w : (angular d).X}
    (he : twice (angular d) w = timeRHS (WP d hd) ν z) (i : Fin d) :
    ∀ᵐ q ∂(angular d).μ,
      coefficients (angular d) w q i +
        productProjection (wave (angular d) q) (total z q) i =
        (ν.val : ℂ) * (-(((angular d).ρ q ^ 2 : ℝ) : ℂ) * coefficients (angular d) z q i) := by
  let g := graphFlux (WP d hd) ((angular d).half z) ((angular d).half z)
  let a := z.val - (twice (angular d) z).val
  have hr : (twice (angular d) w).val = (-ν.val) • a - g.val := by
    rw [he] <;> rfl
  filter_upwards [lower hd w, diffusion hd z, graphFlux_ae (WP d hd)
      ((angular d).half z) ((angular d).half z),
    Lp.coeFn_sub ((-ν.val) • a) g.val, Lp.coeFn_smul (-ν.val) a]
    with q hw hdif hg hs hm
  let S := outputWeight d (angular d).bessel q
  have hs₀ : S ≠ 0 :=
    div_ne_zero (Real.sqrt_pos.mpr (pow_pos ((angular d).bessel_pos q) (d-2))).ne'
      ((angular d).bessel_pos q).ne'
  change g.val q = S • productProjection (wave (angular d) q) (total z q) at hg
  change a q = (angular d).ρ q ^ 2 • (S • coefficients (angular d) z q) at hdif
  rw [hr,hs,Pi.sub_apply,hm,Pi.smul_apply,hdif,hg] at hw
  have hc := congrArg (fun y : Fiber d => y i) hw
  simp only [PiLp.sub_apply, PiLp.smul_apply, Complex.real_smul, Complex.ofReal_neg] at hc
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs₀)
  dsimp only [S] at hc ⊢
  linear_combination -hc

end AngularSymbolProof

/-- All spatial testing terms have one common Fourier representative. -/
theorem angular_symbol (hd : 2 ≤ d) (ν : MMSM.RealViscosity)
    {z w : (angular d).X} (hz : z ∈ (angular d).smoothCore)
    (hw : w ∈ (angular d).smoothCore)
    (he : twice (angular d) w = timeRHS (WP d hd) ν z) (i : Fin d) :
    ∀ᵐ k : Euclidean.Space d ∂volume,
      Cycles.raw w i k +
        (∑ j, PressureSpatial.symbol (Euclidean.basis j) (pairMode (wholeVelocity z) j i) k) +
        PressureSpatial.symbol (Euclidean.basis i) (pressureModes (wholeVelocity z)) k =
      (ν.val : ℂ) * (∑ j, PressureSpatial.symbol (Euclidean.basis j)
        (PressureSpatial.symbol (Euclidean.basis j) (Cycles.raw z i)) k) := by
  have hi : ∀ᵐ q ∂(angular d).μ, Integrable (AngularSymbolProof.integrand z q) (angular d).μ :=
    (WP d hd).graphCase.integrable ((angular d).half z) ((angular d).half z)
  filter_upwards [(Cycles.toAngular d).quasiMeasurePreserving.ae hi,
    (Cycles.toAngular d).quasiMeasurePreserving.ae (AngularSymbolProof.balance hd ν he i)]
    with k hInt h
  rw [add_assoc, ←AngularSymbolProof.projection hd hz k hInt, AngularSymbolProof.laplace]
  exact h

end MMSMPhysical.LocalNative.Deterministic.PW
end
