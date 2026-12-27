import HLChan.Composite194.main

/-!
Dyadic calibration of a varying center. The limit fixes the absolute normalization.
The four-block inequality compares the parent and child centers using the same
reference masses. It does not assume that any single block has positive mass.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.HardyLittlewood.PrimeRoot

/-- Sum a geometric bound on the successive differences along a dyadic ray. -/
theorem dyadic_center_recovery {m : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hm : Tendsto m atTop (𝓝 1)) {E ρ : ℝ} (hE : 0 ≤ E)
    (hr : 0 ≤ ρ) (hr1 : ρ < 1)
    (hstep : ∀ n : ℕ, |m (2 ^ (n + 1) * t) - m (2 ^ n * t)| ≤ E * ρ ^ n) :
    |m t - 1| ≤ E / (1 - ρ) := by
  have hd : 0 < 1 - ρ := sub_pos.mpr hr1
  have hpartial (n : ℕ) :
      |m (2 ^ n * t) - m t| * (1 - ρ) ≤ E * (1 - ρ ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have htri : |m (2 ^ (n + 1) * t) - m t| ≤
          E * ρ ^ n + |m (2 ^ n * t) - m t| := by
        rw [show m (2 ^ (n + 1) * t) - m t =
          (m (2 ^ (n + 1) * t) - m (2 ^ n * t)) + (m (2 ^ n * t) - m t) by ring]
        exact (abs_add_le _ _).trans (add_le_add (hstep n) le_rfl)
      refine (mul_le_mul_of_nonneg_right htri hd.le).trans ?_
      rw [add_mul]
      refine (add_le_add le_rfl ih).trans_eq ?_
      rw [pow_succ ρ]
      ring
  have hseq : Tendsto (fun n : ℕ => 2 ^ n * t) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    have hg (j : ℕ) : j + 1 ≤ 2 ^ j * t := by
      induction j with
      | zero => simpa using ht
      | succ j ih =>
        rw [pow_succ, mul_right_comm]
        omega
    exact hn.trans ((Nat.le_succ n).trans (hg n))
  have hl : Tendsto (fun n : ℕ => m (2 ^ n * t) - m t) atTop (𝓝 (1 - m t)) :=
    (hm.comp hseq).sub tendsto_const_nhds
  have ha : Tendsto (fun n : ℕ => |m (2 ^ n * t) - m t|) atTop (𝓝 |1 - m t|) := by
    simpa only [Real.norm_eq_abs] using hl.norm
  rw [abs_sub_comm]
  refine le_of_tendsto ha (Eventually.of_forall ?_)
  intro n
  refine (le_div_iff₀ hd).mpr ((hpartial n).trans ?_)
  exact mul_le_of_le_one_right hE (sub_le_self _ (pow_nonneg hr n))

/-- A parent block is partitioned into four children. No division is needed. -/
theorem four_block_center_bound (y r : Fin 4 → ℝ) (a b : ℝ) :
    |(a - b) * (∑ i, r i)| ≤
      |(∑ i, y i) - b * (∑ i, r i)| + ∑ i, |y i - a * r i| := by
  have he : (a - b) * (∑ i, r i) =
      ((∑ i, y i) - b * (∑ i, r i)) - ∑ i, (y i - a * r i) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))

/-- Only the combined reference mass must be positive for each comparison. -/
theorem four_block_center_recovery {m : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hm : Tendsto m atTop (𝓝 1)) {E ρ : ℝ} (hE : 0 ≤ E)
    (hr : 0 ≤ ρ) (hr1 : ρ < 1) (y r : ℕ → Fin 4 → ℝ)
    (hmass : ∀ n, 0 < ∑ i, r n i)
    (herr : ∀ n : ℕ,
      |(∑ i, y n i) - m (2 ^ (n + 1) * t) * (∑ i, r n i)| +
        (∑ i, |y n i - m (2 ^ n * t) * r n i|) ≤ E * ρ ^ n * (∑ i, r n i)) :
    |m t - 1| ≤ E / (1 - ρ) := by
  refine dyadic_center_recovery ht hm hE hr hr1 ?_
  intro n
  have h := (four_block_center_bound (y n) (r n)
    (m (2 ^ n * t)) (m (2 ^ (n + 1) * t))).trans (herr n)
  rw [abs_mul, abs_of_pos (hmass n)] at h
  rw [abs_sub_comm]
  exact le_of_mul_le_mul_right h (hmass n)

end MasterPackage.HardyLittlewood.PrimeRoot
