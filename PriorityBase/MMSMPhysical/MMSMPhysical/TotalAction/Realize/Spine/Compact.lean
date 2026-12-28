import MMSMPhysical.TotalAction.Spine.Weighted
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
BX30. Energy and observation on compact classical intervals.
The real inner product is the physical L² pairing. For the transport
algebra H may be a regular subspace equipped with this norm. No
completeness or bounded bilinear map on all of L² is required.
-/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace MMSMPhysical.TotalAction.Realize

structure TraceBlock (ν T : ℝ) (e A R : ℝ → ℝ) : Prop where
  kinetic : ContinuousOn e (Icc 0 T)
  energy : ∀ t ∈ Icc 0 T, 0 ≤ e t
  diss : ∀ t ∈ Ioo 0 T, 0 ≤ A t
  charge : ContinuousOn R (Icc 0 T)
  balance : ∀ t ∈ Ioo 0 T, HasDerivAt e (-(2 * ν * A t)) t

section Pairings

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {V : Type*} [NormedAddCommGroup V]

/-- Pair the velocity equation with its velocity. No lifetime information
is used. The observation can be a Sobolev lift into a second normed space. -/
theorem trace_of_equation {ν T : ℝ} (u : ℝ → H) (Z : ℝ → V)
    (lap transport pressure : ℝ → H) (A : ℝ → ℝ)
    (hu : ContinuousOn u (Icc 0 T)) (hZ : ContinuousOn Z (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt u
      (ν • lap t - transport t - pressure t) t)
    (hA : ∀ t ∈ Ioo 0 T, 0 ≤ A t)
    (hv : ∀ t ∈ Ioo 0 T, ⟪u t, lap t⟫ = -A t)
    (ht : ∀ t ∈ Ioo 0 T, ⟪u t, transport t⟫ = 0)
    (hp : ∀ t ∈ Ioo 0 T, ⟪u t, pressure t⟫ = 0) :
    TraceBlock ν T (fun t => ‖u t‖ ^ 2) A (fun t => ‖Z t‖ ^ 2) := by
  refine ⟨hu.norm.pow 2, fun t _ => sq_nonneg _, hA, hZ.norm.pow 2, ?_⟩
  intro t h
  have der := (hd t h).norm_sq
  rw [inner_sub_right, inner_sub_right, real_inner_smul_right,
    hv t h, ht t h, hp t h] at der
  rw [show -(2 * ν * A t) = 2 * (ν * -A t - 0 - 0) by ring]
  exact der

/-- Bounded mask, orthogonality on its range and the chain rule.
The time derivative on the right is in physical time. -/
theorem masked_mass_deriv (P : H →L[ℝ] H)
    (orth : ∀ x y, ⟪P x, P y⟫ = ⟪P x, y⟫)
    {u : ℝ → H} {du : H} {t : ℝ} (hd : HasDerivAt u du t) :
    HasDerivAt (fun s => ‖P (u s)‖ ^ 2) (2 * ⟪P (u t), du⟫) t := by
  have hp : HasDerivAt (fun s => P (u s)) (P du) t :=
    P.hasFDerivAt.comp_hasDerivAt t hd
  rw [← orth (u t) du]
  exact hp.norm_sq

/-- Expand the transport in (65). The first zero pairing is transport
of the high component. The second uses support at most half the cutoff. -/
theorem three_pairings (B : H →ₗ[ℝ] H →ₗ[ℝ] H) (u v low z w : H)
    (hu : u = v + w) (hv : v = low + z)
    (ht : ⟪w, B u w⟫ = 0) (hs : ⟪w, B low low⟫ = 0) :
    ⟪w, B u u⟫ = ⟪w, B w v⟫ + ⟪w, B z v⟫ + ⟪w, B low z⟫ := by
  have hfirst : ⟪w, B u u⟫ = ⟪w, B u v⟫ := by
    calc
      _ = ⟪w, B u (v + w)⟫ := congrArg (fun x => ⟪w, B u x⟫) hu
      _ = _ := by rw [map_add, inner_add_right, ht, add_zero]
  have hlow : ⟪w, B low v⟫ = ⟪w, B low z⟫ := by
    rw [hv, map_add, inner_add_right, hs, zero_add]
  have hmid : B u = B low + B z + B w := by rw [hu, hv, map_add, map_add]
  rw [hfirst, hmid, LinearMap.add_apply, LinearMap.add_apply,
    inner_add_right, inner_add_right, hlow]
  ring

/-- The dissipative equality before the normalized change of time.
This isolates the physical cancellations from the scalar band estimates. -/
theorem projected_balance (B : H →ₗ[ℝ] H →ₗ[ℝ] H)
    (u v low z w lap grad du : H) (ν A : ℝ)
    (hu : u = v + w) (hv : v = low + z)
    (ht : ⟪w, B u w⟫ = 0) (hs : ⟪w, B low low⟫ = 0)
    (hp : ⟪w, grad⟫ = 0) (hd : ⟪w, lap⟫ = -A)
    (eq : du = ν • lap - B u u - grad) :
    2 * ⟪w, du⟫ + 2 * ν * A =
    -2 * ⟪w, B w v⟫ + -2 * ⟪w, B z v⟫ + -2 * ⟪w, B low z⟫ := by
  rw [eq, inner_sub_right, inner_sub_right, real_inner_smul_right,
    hp, hd, three_pairings B u v low z w hu hv ht hs]
  ring

end Pairings

variable {ν T : ℝ} {e A R : ℝ → ℝ}

theorem TraceBlock.no_gain (s : TraceBlock ν T e A R) (hv : 0 < ν)
    (hT : 0 ≤ T) : e T ≤ e 0 := by
  refine Weighted.first_crossing (dq := fun t => -(2 * ν * A t)) hT
    s.kinetic s.balance (lt_add_one (e 0)) ?_
  intro t ht _
  exact neg_nonpos.mpr (mul_nonneg (by positivity) (s.diss t ht))

/-- The compact data are local. Uniform-in-time high Sobolev bounds
are unnecessary for gluing the charge observations. -/
def OnRay (ν : ℝ) (e A R : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → TraceBlock ν T e A R

theorem OnRay.continuous (w : OnRay ν e A R) : ContinuousOn R (Ici 0) := by
  intro t ht
  have h0 : 0 ≤ t := ht
  have hlt : t < t + 1 := lt_add_one t
  have hh := (w (t+1) (h0.trans_lt hlt)).charge t ⟨h0, hlt.le⟩
  apply hh.mono_of_mem_nhdsWithin
  have hi : Iic (t+1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hlt)
  have hboth : Ici (0 : ℝ) ∩ Iic (t+1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    inter_mem self_mem_nhdsWithin hi
  exact hboth

theorem OnRay.energy_nonneg (w : OnRay ν e A R) : 0 ≤ e 0 :=
  (w 1 zero_lt_one).energy 0 ⟨le_rfl, zero_le_one⟩

end MMSMPhysical.TotalAction.Realize
end
