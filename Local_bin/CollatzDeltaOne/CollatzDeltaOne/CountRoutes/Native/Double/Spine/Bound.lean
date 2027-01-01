import CollatzDeltaOne.CountRoutes.Native.Double.Spine.Cover
import CollatzDeltaOne.CountRoutes.Native.Spine.Rank

/-! Use the length directly in Weighted.period_gain. The argument
adapts ShortPaths.lower_from, with no change in weighted precision. -/
namespace CollatzDeltaOne.CountRoutes.Native.Double
open CollatzDeltaOne.Positive CollatzDeltaOne.Positive.Shortcut
open CollatzAP CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000
open CollatzDeltaOne.Positive.Windows CollatzDeltaOne.Positive.Effective
open Finset Filter Topology
open scoped Classical Real

noncomputable def price (p : ℕ) : ℝ :=
  2544000 / 1000000 * (1 / (16 * (2:ℝ)^p) / CollatzDeltaOne.drift)

noncomputable def bound : ℝ := price budget

theorem lower_with_budget (e : Weighted.Estimate) (p : ℕ)
    (reach : ∀ y : ℕ, y % 3 ≠ 0 → ∃ z, z ≡ y [MOD 3^e.rank] ∧
      ∃ k : ℕ, k < p ∧ orbit k z = 4)
    {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) :
    price p ≤ δ := by
  obtain ⟨A,ha,_,_,hl⟩ := density_limit
  rw [tendsto_nhds_unique hd hl, price, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ drift_pos.le
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  apply Inverse.lower_of_frequent ha
  intro ε he
  refine frequently_atTop.2 ?_
  intro N
  let t := e.start + N
  obtain ⟨z,⟨k,hk,ho⟩,hv⟩ := e.high_on reach (show e.start ≤ t from Nat.le_add_right _ _)
  refine ⟨k+t, (Nat.le_add_left N e.start).trans (Nat.le_add_left t k), ?_⟩
  refine (sub_le_self _ he.le).trans ((Weighted.period_gain hk).trans ?_)
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^k), mul_comm (Inverse.weight _)]
  exact hv.trans ((Weighted.sample_upper e.stride _ _).trans (mass_le_orbit _ ho))

theorem cover (y : ℕ) (hy : y % 3 ≠ 0) :
    ∃ z, z ≡ y [MOD 3^ChainBound.estimate.rank] ∧
      ∃ k : ℕ, k < budget ∧ orbit k z = 4 := by
  rw [show ChainBound.estimate.rank = 2*s+1 by decide]
  exact representatives y hy

theorem lower {δ : ℝ} (hd : HasDensity δ) : bound ≤ δ :=
  lower_with_budget ChainBound.estimate budget cover (Project.share_iff.mp hd)

theorem price_gain {i j : ℕ} (h : i < j) : price j < price i := by
  have hp : (2:ℝ)^i < 2^j := pow_lt_pow_right₀ (by norm_num) h
  unfold price
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  exact div_lt_div_of_pos_right
    (one_div_lt_one_div_of_lt (by positivity)
      (mul_lt_mul_of_pos_left hp (by norm_num))) drift_pos

theorem rounded_lt : 2544000 / 1000000 * floorAt rank < bound :=
  price_gain (budget_lt.trans cap_lt)

theorem exact_dyadic : (1:ℝ) / 2^budget < bound :=
  CollatzDeltaOne.CountRoutes.Native.factor (pow_pos (by norm_num : (0:ℝ) < 2) budget)

theorem dyadic_lt : (1:ℝ) / 2^cap < bound :=
  lt_trans (CollatzDeltaOne.CountRoutes.Native.factor
    (pow_pos (by norm_num : (0:ℝ) < 2) cap)) (price_gain budget_lt)

theorem density :
    ∃ δ : ℝ, HasDensity δ ∧ δ ≤ 1 ∧ bound ≤ δ ∧ (1:ℝ) / 2^cap < δ := by
  obtain ⟨δ, _, hu, hd⟩ := Project.density_exists
  have hl := lower hd
  exact ⟨δ, hd, hu, hl, dyadic_lt.trans_le hl⟩

end CollatzDeltaOne.CountRoutes.Native.Double
