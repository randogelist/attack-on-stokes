import PreLean.Spine.Admission.PAHVRBRSublinear
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! A lower bound on the depth makes the geometric error summable
after multiplication by any fixed power of the stage. -/

namespace Secondgen.Admission

open Filter
open scoped Topology

theorem brCube_tendsto (d : ℕ → ℕ) (hc : ∀ᶠ N in atTop, N ≤ (d N + 2) ^ 3) :
    Tendsto d atTop atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  filter_upwards [hc, eventually_gt_atTop ((B + 2) ^ 3)] with N hN hB
  by_contra! h
  exact hB.not_ge (hN.trans (Nat.pow_le_pow_left (by omega : d N + 2 ≤ B + 2) 3))

theorem brCube_summable (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hc : ∀ᶠ N in atTop, N ≤ (d N + 2) ^ 3) (k : ℕ) :
    Summable (fun N : ℕ => (N : ℝ) ^ k * (3 / 4 : ℝ) ^ (d N)) := by
  have hr : ‖(3 / 4 : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    norm_num
  have ht : Tendsto (fun N => ((d N + 2 : ℕ) : ℝ) ^ (3 * (k + 2)) *
      (3 / 4 : ℝ) ^ (d N + 2)) atTop (𝓝 0) :=
    (summable_pow_mul_geometric_of_norm_lt_one (3 * (k + 2)) hr).tendsto_atTop_zero.comp
      ((tendsto_add_atTop_nat 2).comp hd)
  refine Summable.of_norm_bounded_eventually_nat
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))) ?_
  filter_upwards [hc, eventually_gt_atTop (0 : ℕ),
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < (3 / 4 : ℝ) ^ 2))]
    with N hcube hN hsmall
  have hcast : (N : ℝ) ≤ ((d N + 2 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hcube
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (N : ℝ) ^ k * (3 / 4 : ℝ) ^ d N),
    le_div_iff₀ (by positivity),
    mul_right_comm, ← pow_add]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg N) hcast (k + 2))
    (by positivity : 0 ≤ (3 / 4 : ℝ) ^ d N)).trans ?_
  rw [← pow_mul]
  apply le_of_lt
  apply (mul_lt_mul_iff_left₀ (by norm_num : (0 : ℝ) < (3 / 4 : ℝ) ^ 2)).mp
  rw [one_mul, mul_assoc, ← pow_add]
  exact hsmall

theorem brSqrt_cube :
    (∀ᶠ N in atTop, N ≤ (Nat.sqrt N + 2) ^ 3) ∧
      (∀ᶠ N in atTop, 4 * Nat.sqrt N ≤ N) := by
  constructor
  · refine Eventually.of_forall fun N => ?_
    calc
      N ≤ (Nat.sqrt N).succ ^ 2 := (Nat.lt_succ_sqrt' N).le
      _ ≤ (Nat.sqrt N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (Nat.sqrt N + 2) ^ 3 := pow_le_pow_right₀ (by omega) (by decide)
  · filter_upwards [brSqrt_sublinear.1.eventually_ge_atTop 4] with N hN
    exact (Nat.mul_le_mul_right (Nat.sqrt N) hN).trans (Nat.sqrt_le N)

end Secondgen.Admission
