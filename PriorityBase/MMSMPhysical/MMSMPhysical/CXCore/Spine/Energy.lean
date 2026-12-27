import MMSMPhysical.CXCore.Spine.Response
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BX59. Weighted energy from the ordinary Stokes estimate

The scalar profiles lo, mid, hi are the spatial norms at orders s, s+1/2,
s+1. The force is the norm at order s-1. All time integrals are on the
finite physical interval, including those in the integrating factor.
-/

noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory Set Filter
set_option autoImplicit false

namespace MMSMPhysical.CXCore

/-- Unweighted Stokes inputs on a finite slab. The tensor bound is for the
two terms in the linearization, before interpolation or time weighting. -/
structure StokesEnergy (i : MMSM.Case) where
  B : WindowSpace
  E : Data i →L[ℝ] B.X
  Q : B.X →L[ℝ] B.X →L[ℝ] B.X
  read : B.X → Time → SpaceField i × ScalarField i
  h : ℝ
  ν : ℝ
  D : ℝ
  h_pos : 0 < h
  ν_pos : 0 < ν
  D_pos : 0 < D
  lo : B.X → ℝ → ℝ
  mid : B.X → ℝ → ℝ
  hi : B.X → ℝ → ℝ
  force : B.X → ℝ → ℝ
  trace_ac : ∀ x, AbsolutelyContinuousOnInterval (fun t => lo x t ^ 2) 0 h
  fourth : ∀ v, IntervalIntegrable (fun t => mid v t ^ 4) volume 0 h
  forcing : ∀ x, IntervalIntegrable (fun t => (force x t) ^ 2 / ν) volume 0 h
  norm_sq : ∀ x, ‖x‖ ^ 2 = lo x 0 ^ 2 + ∫ t in (0 : ℝ)..h, force x t ^ 2 / ν
  differential : ∀ x, ∀ᵐ (t : ℝ), t ∈ Icc 0 h →
    deriv (fun r => lo x r ^ 2) t + ν * hi x t ^ 2 ≤
      2 * ν * lo x t ^ 2 + force x t ^ 2 / ν
  interpolation : ∀ x, ∀ᵐ (t : ℝ), t ∈ Icc 0 h → mid x t ^ 2 ≤ lo x t * hi x t
  tensor : ∀ v x, ∀ᵐ (t : ℝ), t ∈ Icc 0 h →
    force (Q v x + Q x v) t ^ 2 ≤ 4 * D ^ 2 * mid v t ^ 2 * mid x t ^ 2
  zero_trace : ∀ v x, lo (Q v x + Q x v) 0 = 0

namespace StokesEnergy

variable {i : MMSM.Case} (A : StokesEnergy i)

def C : ℝ := 32 * A.D ^ 4 / A.ν ^ 3

def exponent (v : A.B.X) (t : ℝ) : ℝ :=
  A.ν * t + A.C * ∫ r in (0 : ℝ)..t, A.mid v r ^ 4

/-- This is w² in BX59. -/
def weightSq (v : A.B.X) (t : ℝ) : ℝ := Real.exp (-2 * A.exponent v t)

def cost (v : A.B.X) : ℝ := Real.exp (A.exponent v A.h)

def input (x : A.B.X) (t : ℝ) : ℝ := A.force x t ^ 2 / A.ν

def weightedInput (v x : A.B.X) (t : ℝ) : ℝ := A.weightSq v t * A.input x t

def energy (v x : A.B.X) : ℝ :=
  A.lo x 0 ^ 2 + ∫ t in (0 : ℝ)..A.h, A.weightedInput v x t

theorem C_nonneg : 0 ≤ A.C := by
  unfold C
  exact div_nonneg (by positivity) (pow_nonneg A.ν_pos.le _)

theorem exponent_nonneg (v : A.B.X) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ A.exponent v t := by
  unfold exponent
  refine add_nonneg (mul_nonneg A.ν_pos.le ht) (mul_nonneg A.C_nonneg ?_)
  exact intervalIntegral.integral_nonneg_of_forall ht
    (fun r => show 0 ≤ A.mid v r ^ 4 by positivity)

theorem exponent_le (v : A.B.X) {t : ℝ} (ht : t ∈ Icc 0 A.h) :
    A.exponent v t ≤ A.exponent v A.h := by
  unfold exponent
  refine add_le_add (mul_le_mul_of_nonneg_left ht.2 A.ν_pos.le)
    (mul_le_mul_of_nonneg_left ?_ A.C_nonneg)
  exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (ae_of_all _ fun r => show 0 ≤ A.mid v r ^ 4 by positivity) (A.fourth v)

private theorem exp_sub_le {a b : ℝ} (ha : a ≤ 0) (hba : b ≤ a) :
    Real.exp a - Real.exp b ≤ a - b := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (Real.exp_pos a).le
  rw [← Real.exp_add, show a + (b - a) = b by ring] at h
  have hk : Real.exp a * (a - b) ≤ a - b :=
    mul_le_of_le_one_left (sub_nonneg.mpr hba) (Real.exp_le_one_iff.mpr ha)
  linarith

private theorem exp_dist_le {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    dist (Real.exp a) (Real.exp b) ≤ dist a b := by
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact exp_sub_le ha h
  · rw [abs_sub_comm (Real.exp a) (Real.exp b), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact exp_sub_le hb h

theorem weight_ac (v : A.B.X) :
    AbsolutelyContinuousOnInterval (A.weightSq v) 0 A.h := by
  let g := fun t => -2 * A.exponent v t
  have hi : AbsolutelyContinuousOnInterval (fun t : ℝ => t) 0 A.h :=
    (contDiff_id.contDiffOn : ContDiffOn ℝ 1 (fun t : ℝ => t) (uIcc 0 A.h)).absolutelyContinuousOnInterval
  have hp := (A.fourth v).absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) (by simp)
  have hg : AbsolutelyContinuousOnInterval g 0 A.h :=
    ((hi.const_mul A.ν).add (hp.const_mul A.C)).const_mul (-2)
  have hn : ∀ t ∈ uIcc 0 A.h, g t ≤ 0 := by
    rw [uIcc_of_le A.h_pos.le]
    exact fun t ht => mul_nonpos_of_nonpos_of_nonneg (by norm_num) (A.exponent_nonneg v ht.1)
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := hg ε hε
  refine ⟨δ, hδ, fun p hp' hlen => lt_of_le_of_lt ?_ (he p hp' hlen)⟩
  exact Finset.sum_le_sum fun j hj =>
    exp_dist_le (hn _ (hp'.1 j hj).1) (hn _ (hp'.1 j hj).2)

theorem integrable (v x : A.B.X) :
    IntervalIntegrable (A.weightedInput v x) volume 0 A.h :=
  (A.forcing x).continuousOn_mul (A.weight_ac v).continuousOn

theorem upper (v x : A.B.X) : A.energy v x ≤ ‖x‖ ^ 2 := by
  rw [A.norm_sq x, energy]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_on A.h_pos.le
    (A.integrable v x) (A.forcing x) ?_)
  intro t ht
  exact mul_le_of_le_one_left (div_nonneg (sq_nonneg _) A.ν_pos.le)
    (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (A.exponent_nonneg v ht.1)))

theorem lower (v x : A.B.X) : ‖x‖ ^ 2 ≤ A.cost v ^ 2 * A.energy v x := by
  have hc : 1 ≤ A.cost v ^ 2 := by
    rw [cost, sq, ← Real.exp_add]
    exact Real.one_le_exp (add_nonneg (A.exponent_nonneg v A.h_pos.le)
      (A.exponent_nonneg v A.h_pos.le))
  rw [A.norm_sq x, energy, mul_add, ← intervalIntegral.integral_const_mul]
  refine add_le_add (le_mul_of_one_le_left (sq_nonneg _) hc)
    (intervalIntegral.integral_mono_on A.h_pos.le (A.forcing x)
      ((A.integrable v x).const_mul _) ?_)
  intro t ht
  change A.input x t ≤ A.cost v ^ 2 * (A.weightSq v t * A.input x t)
  rw [← mul_assoc]
  apply le_mul_of_one_le_left (div_nonneg (sq_nonneg _) A.ν_pos.le)
  rw [cost, weightSq, sq, ← Real.exp_add, ← Real.exp_add]
  exact Real.one_le_exp (by linarith [A.exponent_le v ht])

/-- The exact remainder for the BX59 Young inequality. -/
theorem young (V Y Z : ℝ) :
    4 * (4 * A.D ^ 2 * V ^ 2 * (Y * Z) / A.ν) ≤
      A.ν * Z ^ 2 + 2 * A.C * V ^ 4 * Y ^ 2 := by
  have hν := A.ν_pos.ne'
  apply sub_nonneg.mp
  have hid : A.ν * Z ^ 2 + 2 * A.C * V ^ 4 * Y ^ 2 -
      4 * (4 * A.D ^ 2 * V ^ 2 * (Y * Z) / A.ν) =
      A.ν * (Z - 8 * A.D ^ 2 * V ^ 2 * Y / A.ν ^ 2) ^ 2 := by
    unfold C
    field_simp
    <;> ring
  rw [hid]
  exact mul_nonneg A.ν_pos.le (sq_nonneg _)

def stored (v x : A.B.X) (t : ℝ) : ℝ := A.weightSq v t * A.lo x t ^ 2

theorem stored_ac (v x : A.B.X) :
    AbsolutelyContinuousOnInterval (A.stored v x) 0 A.h :=
  (A.weight_ac v).mul (A.trace_ac x)

theorem dissipation (v x : A.B.X) :
    (fun t => 4 * A.weightedInput v (A.Q v x + A.Q x v) t + deriv (A.stored v x) t)
      ≤ᵐ[volume.restrict (Icc 0 A.h)] A.weightedInput v x := by
  change ∀ᵐ t ∂volume.restrict (Icc 0 A.h),
    4 * A.weightedInput v (A.Q v x + A.Q x v) t + deriv (A.stored v x) t ≤
      A.weightedInput v x t
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [A.tensor v x, A.interpolation x, A.differential x,
    (A.fourth v).ae_hasDerivAt_integral, (A.trace_ac x).ae_differentiableAt]
    with t htensor hinterp hdyn hp hy ht
  have hu : t ∈ uIcc 0 A.h := by rwa [uIcc_of_le A.h_pos.le]
  have hp' := hp hu 0 (by simp)
  have hd := ((hasDerivAt_id' t).const_mul A.ν).add (hp'.const_mul A.C)
  rw [mul_one] at hd
  have hw : HasDerivAt (A.weightSq v)
      (A.weightSq v t * (-2 * (A.ν + A.C * A.mid v t ^ 4))) t :=
    (hd.const_mul (-2)).exp
  have hder : deriv (A.stored v x) t =
      A.weightSq v t * (-2 * (A.ν + A.C * A.mid v t ^ 4)) * (A.lo x t ^ 2) +
      A.weightSq v t * deriv (fun r => A.lo x r ^ 2) t :=
    (hw.mul (hy hu).hasDerivAt).deriv
  have hb : 4 * A.input (A.Q v x + A.Q x v) t ≤
      A.ν * A.hi x t ^ 2 + 2 * A.C * A.mid v t ^ 4 * A.lo x t ^ 2 := by
    refine le_trans ?_ (A.young (A.mid v t) (A.lo x t) (A.hi x t))
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      ((htensor ht).trans (mul_le_mul_of_nonneg_left (hinterp ht) (by positivity)))
      A.ν_pos.le) (by norm_num)
  have raw : 4 * A.input (A.Q v x + A.Q x v) t +
      (-2 * (A.ν + A.C * A.mid v t ^ 4) * A.lo x t ^ 2 +
        deriv (fun r => A.lo x r ^ 2) t) ≤ A.input x t := by
    unfold input at hb ⊢
    linarith only [hb, hdyn ht]
  change 4 * (A.weightSq v t * A.input (A.Q v x + A.Q x v) t) +
    deriv (A.stored v x) t ≤ A.weightSq v t * A.input x t
  rw [hder]
  have hw0 : 0 ≤ A.weightSq v t := (Real.exp_pos _).le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left raw hw0)
  ring

theorem step (v x : A.B.X) :
    A.energy v (A.Q v x + A.Q x v) ≤ (1 / 4 : ℝ) * A.energy v x := by
  have hf := (A.integrable v (A.Q v x + A.Q x v)).const_mul 4
  have hac := A.stored_ac v x
  have h := intervalIntegral.integral_mono_ae_restrict A.h_pos.le
    (hf.add hac.intervalIntegrable_deriv) (A.integrable v x) (A.dissipation v x)
  rw [intervalIntegral.integral_add hf hac.intervalIntegrable_deriv,
    intervalIntegral.integral_const_mul, hac.integral_deriv_eq_sub] at h
  have initial : A.stored v x 0 = A.lo x 0 ^ 2 := by
    simp [stored, weightSq, exponent]
  have terminal : 0 ≤ A.stored v x A.h := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  rw [initial] at h
  unfold energy
  rw [A.zero_trace v x]
  linarith only [h, terminal]

def weighted (v : A.B.X) : WeightedEnergy (A.Q v + A.Q.flip v) where
  energy := A.energy v
  cost := A.cost v
  cost_nonneg := (Real.exp_pos _).le
  upper := A.upper v
  lower := A.lower v
  step := A.step v

def slab : Slab i where
  B := A.B
  E := A.E
  Q := A.Q
  read := A.read
  weighted := A.weighted

theorem inverse_bound (v : A.B.X) :
    ‖(A.slab.stokes.L v).symm.toContinuousLinearMap‖ ≤
      2 * Real.exp (A.ν * A.h + (32 * A.D ^ 4 / A.ν ^ 3) *
        ∫ t in (0 : ℝ)..A.h, A.mid v t ^ 4) := by
  rw [mul_comm (2 : ℝ)]
  exact A.slab.inverse_bound v

end StokesEnergy
end MMSMPhysical.CXCore
end
