import MMSMPhysical.CXCore.Spine.Mild
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
BX56. Build the continuous trajectory space and the bilinear Duhamel integral.
P(s) is s times the signed heat-divergence operator on a product. In the
physical realization P vanishes for s ≤ 0. The substitution s = δ t z⁴
keeps the integrand bounded. The time t ranges from 0 to 1.
-/

noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory Set
open scoped ENNReal Interval
set_option autoImplicit false

namespace MMSMPhysical.CXCore

/-- Scalar Fourier bound at squared angular frequency r and lag s. -/
theorem heat_symbol {ν s r : ℝ} (hν : 0 < ν) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    s ^ 4 * r ^ 3 * Real.exp (-(ν * s * r)) ^ 4 ≤ s / ν ^ 3 := by
  let x := ν * s * r
  have hx : 0 ≤ x := mul_nonneg (mul_nonneg hν.le hs) hr
  have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have he' : x * Real.exp (-x) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one x).trans (Real.exp_le_one_iff.mpr (by norm_num))
  have h3 := pow_le_pow_left₀ (mul_nonneg hx (Real.exp_pos (-x)).le) he' 3
  rw [one_pow] at h3
  apply (le_div_iff₀ (pow_pos hν 3)).mpr
  calc
    _ = s * ((x * Real.exp (-x)) ^ 3 * Real.exp (-x)) := by dsimp [x]; ring
    _ ≤ s * (1 * 1) := mul_le_mul_of_nonneg_left
      (mul_le_mul h3 he (Real.exp_pos _).le zero_le_one) hs
    _ = s := by ring

/-- The spatial estimate takes any uniform bound for the scalar multiplier.
The Fourier product estimate and the native spatial realization are inputs. -/
structure HeatKernel (ν : MMSM.RealViscosity) where
  B : WindowSpace
  D : ℝ
  pos : 0 < D
  P : ℝ → B.X →L[ℝ] B.X →L[ℝ] B.X
  continuous : Continuous P
  multiplier : ∀ s C : ℝ, 0 ≤ s → 0 ≤ C →
    (∀ r : ℝ, 0 ≤ r → s ^ 4 * r ^ 3 * Real.exp (-(ν.val * s * r)) ^ 4 ≤ C) →
      ‖P s‖ ^ 4 ≤ D ^ 4 * C

namespace HeatKernel

variable {ν : MMSM.RealViscosity} (H : HeatKernel ν)

abbrev UnitTime := Icc (0 : ℝ) 1
abbrev Path := C(UnitTime, H.B.X)

def space : WindowSpace where
  X := H.Path

def K : ℝ := 256 * H.D ^ 4 / ν.val ^ 3

theorem K_pos : 0 < H.K := by
  have hd := H.pos
  have hν := ν.property
  unfold K
  positivity

theorem regularized (s : ℝ) (hs : 0 ≤ s) :
    ‖H.P s‖ ^ 4 ≤ H.D ^ 4 * (s / ν.val ^ 3) :=
  H.multiplier s _ hs (div_nonneg hs (pow_nonneg ν.property.le 3))
    (fun _ hr => heat_symbol ν.property hs hr)

def radius (δ : ℝ) : ℝ := Real.sqrt (Real.sqrt (H.K * δ))

theorem radius_nonneg (δ : ℝ) : 0 ≤ H.radius δ := Real.sqrt_nonneg _

theorem radius_fourth {δ : ℝ} (hδ : 0 < δ) :
    H.radius δ ^ 4 = H.K * δ := by
  unfold radius
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (mul_nonneg H.K_pos.le hδ.le)]

def earlier (t : UnitTime) (z : ℝ) : UnitTime :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (t.val * (1 - z ^ 4))

def block (δ : ℝ) (t : UnitTime) (z : ℝ) : H.B.X →L[ℝ] H.B.X →L[ℝ] H.B.X :=
  (4 / z : ℝ) • H.P (δ * t.val * z ^ 4)

theorem block_norm {δ : ℝ} (hδ : 0 < δ) (t : UnitTime) {z : ℝ} (hz : 0 < z) :
    ‖H.block δ t z‖ ≤ H.radius δ := by
  have ht := t.property.1
  have hs : 0 ≤ δ * t.val * z ^ 4 := mul_nonneg (mul_nonneg hδ.le ht) (by positivity)
  have hf : ‖H.block δ t z‖ ^ 4 ≤ H.radius δ ^ 4 := by
    rw [H.radius_fourth hδ, block]
    have hscale := ContinuousLinearMap.opNorm_smul_le (4 / z : ℝ)
      (H.P (δ * t.val * z ^ 4))
    refine (pow_le_pow_left₀ (norm_nonneg _) hscale 4).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hz), mul_pow]
    calc
      _ ≤ (4 / z) ^ 4 * (H.D ^ 4 * (δ * t.val * z ^ 4 / ν.val ^ 3)) :=
        mul_le_mul_of_nonneg_left (H.regularized _ hs) (by positivity)
      _ = H.K * δ * t.val := by
        rw [div_pow, div_mul_eq_mul_div]
        apply (div_eq_iff (pow_ne_zero 4 hz.ne')).mpr
        unfold K
        ring
      _ ≤ H.K * δ := mul_le_of_le_one_right (mul_nonneg H.K_pos.le hδ.le) t.property.2
  exact le_of_not_gt fun h =>
    (not_lt_of_ge hf) (pow_lt_pow_left₀ h (H.radius_nonneg δ) (by decide : (4 : ℕ) ≠ 0))

def integrand (δ : ℝ) (u v : H.Path) (t : UnitTime) (z : ℝ) : H.B.X :=
  H.block δ t z (u (earlier t z)) (v (earlier t z))

theorem integrand_bound {δ : ℝ} (hδ : 0 < δ) (u v : H.Path)
    (t : UnitTime) (z : ℝ) (hz : z ∈ Ι (0 : ℝ) 1) :
    ‖H.integrand δ u v t z‖ ≤ H.radius δ * ‖u‖ * ‖v‖ := by
  rw [uIoc_of_le zero_le_one] at hz
  exact (H.block δ t z).le_of_opNorm₂_le_of_le (H.block_norm hδ t hz.1)
    (u.norm_coe_le_norm (earlier t z)) (v.norm_coe_le_norm (earlier t z))

theorem measurable (δ : ℝ) (u v : H.Path) (t : UnitTime) :
    AEStronglyMeasurable (H.integrand δ u v t) (volume.restrict (Ι (0 : ℝ) 1)) := by
  rw [uIoc_of_le zero_le_one]
  have hp : Continuous (fun z : ℝ => H.P (δ * t.val * z ^ 4)) :=
    H.continuous.comp (by fun_prop : Continuous (fun z : ℝ => δ * t.val * z ^ 4))
  have hr : Continuous (earlier t) :=
    continuous_projIcc.comp (by fun_prop : Continuous (fun z : ℝ => t.val * (1 - z ^ 4)))
  have hs : ContinuousOn (fun z : ℝ => 4 / z) (Ioc (0 : ℝ) 1) :=
    continuousOn_const.div continuousOn_id (fun _ hz => hz.1.ne')
  exact (((hs.smul hp.continuousOn).clm_apply (u.continuous.comp hr).continuousOn).clm_apply
    (v.continuous.comp hr).continuousOn).aestronglyMeasurable measurableSet_Ioc

theorem integrable {δ : ℝ} (hδ : 0 < δ) (u v : H.Path) (t : UnitTime) :
    IntervalIntegrable (H.integrand δ u v t) volume 0 1 := by
  have h : IntervalIntegrable (fun _ => H.radius δ * ‖u‖ * ‖v‖) volume 0 1 :=
    intervalIntegrable_const
  refine h.mono_fun' (H.measurable δ u v t) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with z hz
  exact H.integrand_bound hδ u v t z hz

theorem continuous_time (δ : ℝ) (u v : H.Path) (z : ℝ) :
    Continuous (fun t => H.integrand δ u v t z) := by
  have hp : Continuous (fun t : UnitTime => H.P (δ * t.val * z ^ 4)) :=
    H.continuous.comp (by fun_prop : Continuous (fun t : UnitTime => δ * t.val * z ^ 4))
  have hr : Continuous (fun t => earlier t z) :=
    continuous_projIcc.comp (by fun_prop : Continuous (fun t : UnitTime => t.val * (1 - z ^ 4)))
  have h4 : Continuous (fun _ : UnitTime => (4 / z : ℝ)) := continuous_const
  exact ((h4.smul hp).clm_apply (u.continuous.comp hr)).clm_apply (v.continuous.comp hr)

def integral {δ : ℝ} (hδ : 0 < δ) (u v : H.Path) : H.Path where
  toFun t := ∫ z in (0 : ℝ)..1, H.integrand δ u v t z
  continuous_toFun := intervalIntegral.continuous_of_dominated_interval
    (F := H.integrand δ u v) (bound := fun _ => H.radius δ * ‖u‖ * ‖v‖)
    (H.measurable δ u v) (fun t => Filter.Eventually.of_forall (H.integrand_bound hδ u v t))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun z _ => H.continuous_time δ u v z))

theorem integral_norm {δ : ℝ} (hδ : 0 < δ) (u v : H.Path) :
    ‖H.integral hδ u v‖ ≤ H.radius δ * ‖u‖ * ‖v‖ := by
  have hr := H.radius_nonneg δ
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ H.radius δ * ‖u‖ * ‖v‖)).mpr
  intro t
  change ‖∫ z in (0 : ℝ)..1, H.integrand δ u v t z‖ ≤ H.radius δ * ‖u‖ * ‖v‖
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (H.integrand_bound hδ u v t)
  simpa only [sub_zero, abs_one, mul_one] using h

def responseLinear {δ : ℝ} (hδ : 0 < δ) : H.Path →ₗ[ℝ] H.Path →ₗ[ℝ] H.Path := by
  refine LinearMap.mk₂ ℝ (H.integral hδ) ?_ ?_ ?_ ?_
  · intro u w v
    apply ContinuousMap.ext
    intro t
    change (∫ z in (0 : ℝ)..1, H.integrand δ (u + w) v t z) =
      (∫ z in (0 : ℝ)..1, H.integrand δ u v t z) + ∫ z in (0 : ℝ)..1, H.integrand δ w v t z
    rw [← intervalIntegral.integral_add (H.integrable hδ u v t) (H.integrable hδ w v t)]
    apply intervalIntegral.integral_congr
    intro z _
    simp only [integrand, ContinuousMap.add_apply, map_add, add_apply]
  · intro c u v
    apply ContinuousMap.ext
    intro t
    change (∫ z in (0 : ℝ)..1, H.integrand δ (c • u) v t z) =
      c • ∫ z in (0 : ℝ)..1, H.integrand δ u v t z
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro z _
    simp only [integrand, ContinuousMap.smul_apply, map_smul, smul_apply]
  · intro u v w
    apply ContinuousMap.ext
    intro t
    change (∫ z in (0 : ℝ)..1, H.integrand δ u (v + w) t z) =
      (∫ z in (0 : ℝ)..1, H.integrand δ u v t z) + ∫ z in (0 : ℝ)..1, H.integrand δ u w t z
    rw [← intervalIntegral.integral_add (H.integrable hδ u v t) (H.integrable hδ u w t)]
    apply intervalIntegral.integral_congr
    intro z _
    simp only [integrand, ContinuousMap.add_apply, map_add]
  · intro c u v
    apply ContinuousMap.ext
    intro t
    change (∫ z in (0 : ℝ)..1, H.integrand δ u (c • v) t z) =
      c • ∫ z in (0 : ℝ)..1, H.integrand δ u v t z
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro z _
    simp only [integrand, ContinuousMap.smul_apply, map_smul]

private def positiveQ {δ : ℝ} (hδ : 0 < δ) :
    H.space.X →L[ℝ] H.space.X →L[ℝ] H.space.X :=
  (H.responseLinear hδ).mkContinuous₂ (H.radius δ) (H.integral_norm hδ)

def Q (δ : ℝ) : H.space.X →L[ℝ] H.space.X →L[ℝ] H.space.X :=
  if hδ : 0 < δ then H.positiveQ hδ else 0

private theorem Q_pos {δ : ℝ} (hδ : 0 < δ) : H.Q δ = H.positiveQ hδ := by
  unfold Q
  exact dif_pos hδ

theorem Q_apply {δ : ℝ} (hδ : 0 < δ) (u v : H.Path) (t : UnitTime) :
    (show H.Path from H.Q δ u v) t = ∫ z in (0 : ℝ)..1, H.integrand δ u v t z := by
  have he := congrArg (fun q : H.space.X →L[ℝ] H.space.X →L[ℝ] H.space.X =>
    (show H.Path from q u v) t) (H.Q_pos hδ)
  exact he

theorem response (δ : ℝ) (hδ : 0 < δ) : ‖H.Q δ‖ ^ 4 ≤ H.K * δ := by
  have hn : ‖H.Q δ‖ ≤ H.radius δ := by
    rw [H.Q_pos hδ]
    refine (H.positiveQ hδ).opNorm_le_bound₂ (H.radius_nonneg δ) ?_
    intro u v
    exact H.integral_norm hδ u v
  exact (pow_le_pow_left₀ (H.Q δ).opNorm_nonneg hn 4).trans_eq (H.radius_fourth hδ)

end HeatKernel
end MMSMPhysical.CXCore
end
