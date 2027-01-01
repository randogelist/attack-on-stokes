import CollatzDeltaOne.CountRoutes.Native.Cubic.Spine.Cover
import CollatzDeltaOne.CountRoutes.Native.Tilt.Spine.Average
import CollatzDeltaOne.CountRoutes.Native.Double.Spine.Bound

/-! Keep the full retained mass at the actual trace width. The
decimal corollary can afford the coarser power and three extra bits. -/
namespace CollatzDeltaOne.CountRoutes.Native.Cubic
open CollatzDeltaOne.Positive CollatzAP
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000
open CollatzDeltaOne.Positive.Windows CollatzDeltaOne.Positive.Effective
open Finset Filter Topology CollatzUniformPrefixBound
open scoped Classical Real

noncomputable def bound : ℝ := Double.price cap
noncomputable def sharpPrice (p : ℕ) : ℝ :=
  35254344 / 100000000 * (1 / (16 * (2:ℝ)^p) / CollatzDeltaOne.drift)
noncomputable def exactBound : ℝ := sharpPrice steps

private theorem payment {p k : ℕ} (hk : k < p) :
    4 * (35254344 / 100000000 * (1 / (16 * (2:ℝ)^p))) ≤
      (4406793/100000000) / (2:ℝ)^k := by
  have hh : (2:ℝ)^(k+1) ≤ 2^p := pow_le_pow_right₀ (by norm_num) hk
  rw [pow_succ] at hh
  rw [← mul_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh]

theorem lower_from {p : ℕ}
    (cover : ∀ y : ℕ, y % 3 ≠ 0 → ∃ z, z ≡ y [MOD 3^Refined.CountRoutesTilt.precision] ∧
      ∃ k : ℕ, k < p ∧ orbit k z = 4)
    {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) :
    sharpPrice p ≤ δ := by
  obtain ⟨A,ha,_,_,hl⟩ := density_limit
  rw [tendsto_nhds_unique hd hl, sharpPrice, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ drift_pos.le
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  apply Inverse.lower_of_frequent ha
  intro ε he
  refine frequently_atTop.2 ?_
  intro N
  let t := Refined.CountRoutesTilt.chainStart + N
  obtain ⟨z,⟨k,hk,ho⟩,hv⟩ := Refined.CountRoutesTilt.high_on cover (show Refined.CountRoutesTilt.chainStart ≤ t from Nat.le_add_right _ _)
  refine ⟨k+t, (Nat.le_add_left N Refined.CountRoutesTilt.chainStart).trans (Nat.le_add_left t k), ?_⟩
  refine (sub_le_self _ he.le).trans ((payment hk).trans ?_)
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^k), mul_comm (Inverse.weight _)]
  exact hv.trans ((Weighted.sample_upper 34 _ _).trans (mass_le_orbit _ ho))

theorem lower {δ : ℝ} (hd : HasDensity δ) : exactBound ≤ δ :=
  lower_from (p := steps) (fun y _ => all_classes y) (Project.share_iff.mp hd)

private theorem full_mass (p : ℕ) : Double.price (p+3) < sharpPrice p := by
  have hd := CollatzDeltaOne.drift_pos
  have hp : (0:ℝ) < 2^p := pow_pos (by norm_num) _
  unfold Double.price sharpPrice
  rw [pow_add (2:ℝ) p 3]
  field_simp <;> norm_num

theorem sharpen : bound < exactBound :=
  lt_trans (Double.price_gain (Nat.add_lt_add_right steps_lt 3)) (full_mass steps)

theorem strict_exact : (1:ℝ) / 2^(steps+3) < exactBound :=
  lt_trans (CollatzDeltaOne.CountRoutes.Native.factor
    (pow_pos (by norm_num : (0:ℝ) < 2) (steps+3))) (full_mass steps)

theorem dyadic_lt : (1:ℝ) / 2^cap < bound :=
  CollatzDeltaOne.CountRoutes.Native.factor (pow_pos (by norm_num : (0:ℝ) < 2) cap)

private theorem fits {i j : ℕ} (hi : 1 ≤ i) (hj : i < j) :
    (3:ℕ)^i + 3 < 2 * 3^j := by
  have hl := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hi
  have hu := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show i+1 ≤ j from hj)
  rw [pow_one] at hl
  rw [pow_succ] at hu
  omega

theorem gain : NarrowBound.bound < bound :=
  Double.price_gain (i := cap) (j := 2*3^(NarrowBound.rank-1))
    (fits (i := power) (j := NarrowBound.rank-1) (by decide) (by decide))

private theorem compare_budget {i j k : ℕ} (hi : 1 ≤ i) (hj : i < j) (hk : j ≤ k) :
    (3:ℕ)^i + 3 < 265934528401096 * 3^k - 14 * 3^j := by
  have h := fits hi hj
  have h' := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hk
  omega

theorem gain_r6 : Double.bound < bound :=
  Double.price_gain (i := cap) (j := Double.budget)
    (compare_budget (i := power) (j := 540000000000000000001)
      (k := 540000000023237900071) (by decide) (by decide) (by decide))

theorem density :
    ∃ δ : ℝ, HasDensity δ ∧ δ ≤ 1 ∧ bound ≤ δ ∧ (1:ℝ) / 2^cap < δ := by
  obtain ⟨δ, _, hu, hd⟩ := Project.density_exists
  have hl := sharpen.le.trans (lower hd)
  exact ⟨δ,hd,hu,hl,dyadic_lt.trans_le hl⟩

end CollatzDeltaOne.CountRoutes.Native.Cubic
