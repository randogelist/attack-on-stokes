import AttackOnTPC.RHTPC.Spine.AbelGap
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Positivity, mass and endpoint limits of the Abel windows

With x = s log k the tail factors as exp(-x) times the secant
(1 - exp(-x))/x. Both factors are positive and decreasing on x > 0.
The exponential tangent inequality controls the secant at both ends.
-/

set_option autoImplicit false
noncomputable section

open Filter Topology

namespace AttackOnTPC.RHTPC

private def abelSecant (x : ℝ) : ℝ := (1 - Real.exp (-x)) / x

private theorem abelSecant_bounds {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ abelSecant x ∧ abelSecant x ≤ 1 := by
  unfold abelSecant
  constructor
  · have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    apply (le_div_iff₀ hx).mpr
    linarith only [h]
  · apply (div_le_iff₀ hx).mpr
    linarith only [Real.add_one_le_exp (-x)]

private theorem abelSecant_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    abelSecant b ≤ abelSecant a := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a-b)) (Real.exp_pos (-a)).le
  rw [← Real.exp_add, show a-b + -a = -b by ring] at h
  have hlo := (le_div_iff₀ ha).mp (abelSecant_bounds ha).1
  have h₁ := mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr hab)
  have h₂ := mul_le_mul_of_nonneg_left h ha.le
  unfold abelSecant
  apply (div_le_div_iff₀ (ha.trans_le hab) ha).mpr
  linarith only [h₁, h₂]

private theorem abel_log_pos {k : ℕ} (hk : 2 ≤ k) : 0 < Real.log k :=
  Real.log_pos (by exact_mod_cast (show 1 < k from hk))

private theorem abelTail_factor (s : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    abelTail s k = Real.exp (-(s * Real.log k)) * abelSecant (s * Real.log k) := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [abelTail, Real.rpow_def_of_pos hk0, Real.rpow_def_of_pos hk0,
    show Real.log k * -s = -(s * Real.log k) by ring,
    show Real.log k * -(2*s) = -(s * Real.log k) + -(s * Real.log k) by ring,
    Real.exp_add, abelSecant, ← mul_div_assoc, mul_sub, mul_one]

theorem abelWeight_nonneg {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ abelWeight s k := by
  have hk' : 2 ≤ k+1 := by omega
  have ha := mul_pos hs (abel_log_pos hk)
  have hab : s * Real.log k ≤ s * Real.log (k+1 : ℕ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log
      (by exact_mod_cast (show 0 < k by omega) : 0 < (k : ℝ))
      (Nat.cast_le.mpr (Nat.le_succ k))) hs.le
  rw [abelWeight, sub_nonneg, abelTail_factor s hk', abelTail_factor s hk]
  exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hab)) (abelSecant_anti ha hab)
    ((Real.exp_pos _).le.trans (abelSecant_bounds (ha.trans_le hab)).1) (Real.exp_pos _).le

theorem abelWeight_sum {s : ℝ} {N K : ℕ} (_hN : 2 ≤ N) (hK : N ≤ K) :
    (∑ k ∈ Finset.Icc N K, abelWeight s k) = abelTail s N - abelTail s (K+1) := by
  simpa only [abelWeight, ← Finset.sum_neg_distrib, neg_sub] using
    congrArg (fun x : ℝ => -x) (Finset.sum_Icc_sub hK (abelTail s))

theorem abelTail_bounds {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 2 ≤ k) :
    Real.exp (-(s * Real.log k)) ^ 2 ≤ abelTail s k ∧
      abelTail s k ≤ Real.exp (-(s * Real.log k)) := by
  have hx := mul_pos hs (abel_log_pos hk)
  obtain ⟨hl, hu⟩ := abelSecant_bounds hx
  rw [abelTail_factor s hk, sq]
  exact ⟨mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le,
    mul_le_of_le_one_right (Real.exp_pos _).le hu⟩

theorem abelTail_le_one {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 2 ≤ k) :
    abelTail s k ≤ 1 :=
  (abelTail_bounds hs hk).2.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hs (abel_log_pos hk)).le))

theorem abelTail_nonneg {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ abelTail s k :=
  (sq_nonneg _).trans (abelTail_bounds hs hk).1

theorem abelWeight_sum_le_one {s : ℝ} (hs : 0 < s) {N K : ℕ} (hN : 2 ≤ N) (hK : N ≤ K) :
    (∑ k ∈ Finset.Icc N K, abelWeight s k) ≤ 1 := by
  rw [abelWeight_sum hN hK]
  exact (sub_le_self _ (abelTail_nonneg hs (by omega : 2 ≤ K+1))).trans (abelTail_le_one hs hN)

theorem abelTail_zero (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun s => abelTail s k) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hc : Continuous (fun s : ℝ => Real.exp (-(s * Real.log k)) ^ 2) := by fun_prop
  have hl : Tendsto (fun s : ℝ => Real.exp (-(s * Real.log k)) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hp : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (hp.mono fun _ hs => (abelTail_bounds hs hk).1)
    (hp.mono fun _ hs => abelTail_le_one hs hk)

theorem abelTail_atTop (s : ℝ) (hs : 0 < s) : Tendsto (abelTail s) atTop (𝓝 0) := by
  have hu : Tendsto (fun k : ℕ => (k : ℝ) ^ (-s)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    exact abelTail_nonneg hs hk
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    rw [Real.rpow_def_of_pos hk0, show Real.log k * -s = -(s * Real.log k) by ring]
    exact (abelTail_bounds hs hk).2

end AttackOnTPC.RHTPC
