import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-! Pass from the finite counting inequality to lower natural density and to density one. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.OddDensity

open Filter
open scoped Topology

private theorem rate_le_one {I : ℕ → ℕ} (hI : ∀ n, I n ≤ n) (n : ℕ) :
    (I n : ℝ) / n ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  apply (div_le_iff₀ hp).mpr
  rw [one_mul]
  exact Nat.cast_le.mpr (hI n)

private theorem rate_nonneg (I : ℕ → ℕ) (n : ℕ) :
    0 ≤ (I n : ℝ) / n :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem five_div_sq :
    Tendsto (fun n : ℕ => (5 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  simpa only [div_div, sq] using
    (tendsto_const_div_atTop_nhds_zero_nat (5 : ℝ)).div_atTop hn

theorem density_transfer (B : ℕ → ℝ) (I E : ℕ → ℕ)
    (hI : ∀ n, I n ≤ n)
    (hE : Tendsto (fun n => (E n : ℝ) / n) atTop (𝓝 0))
    (hbound : ∀ n : ℕ, (n : ℝ) ≤ (I n : ℝ) + (E n : ℝ) + Real.sqrt (B n + 5))
    (hB : IsBoundedUnder (· ≤ ·) atTop (fun n => B n / (n : ℝ) ^ 2)) :
    1 - Real.sqrt (limsup (fun n => B n / (n : ℝ) ^ 2) atTop) ≤
      liminf (fun n => (I n : ℝ) / n) atTop := by
  have hcb : IsCoboundedUnder (· ≥ ·) atTop (fun n => (I n : ℝ) / n) :=
    isCoboundedUnder_ge_of_le atTop (x := (1 : ℝ)) (rate_le_one hI)
  have hlo : IsBoundedUnder (· ≥ ·) atTop (fun n => (I n : ℝ) / n) :=
    isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
      (Eventually.of_forall (rate_nonneg I))
  apply (le_liminf_iff hcb hlo).mpr
  intro y hy
  let L := limsup (fun n => B n / (n : ℝ) ^ 2) atTop
  have hy' : Real.sqrt L < 1 - y := by
    change y < 1 - Real.sqrt L at hy
    linarith
  obtain ⟨z, hz, hzy⟩ := exists_between hy'
  have hz0 : 0 < z := lt_of_le_of_lt (Real.sqrt_nonneg _) hz
  have hL : L < z ^ 2 := (Real.sqrt_lt' hz0).mp hz
  obtain ⟨b, hb, hbz⟩ := exists_between hL
  have hbudget : ∀ᶠ n : ℕ in atTop, B n / (n : ℝ) ^ 2 < b :=
    eventually_lt_of_limsup_lt hb hB
  have hsmall : ∀ᶠ n : ℕ in atTop, (5 : ℝ) / (n : ℝ) ^ 2 < z ^ 2 - b :=
    five_div_sq.eventually (gt_mem_nhds (sub_pos.mpr hbz))
  have hmiss : ∀ᶠ n : ℕ in atTop, (E n : ℝ) / n < 1 - y - z :=
    hE.eventually (gt_mem_nhds (sub_pos.mpr hzy))
  filter_upwards [eventually_gt_atTop (0 : ℕ), hbudget, hsmall, hmiss]
    with n hn hnB hn5 hnE
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hu : (B n + 5) / (n : ℝ) ^ 2 < z ^ 2 := by
    rw [add_div]
    linarith only [hnB, hn5]
  have hs := (Real.sqrt_lt' hz0).mpr hu
  rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hp.le] at hs
  have hc := div_le_div_of_nonneg_right (hbound n) hp.le
  rw [div_self hp.ne', add_div, add_div] at hc
  linarith only [hc, hs, hnE]

theorem density_one (B : ℕ → ℝ) (I E : ℕ → ℕ)
    (hI : ∀ n, I n ≤ n)
    (hE : Tendsto (fun n => (E n : ℝ) / n) atTop (𝓝 0))
    (hbound : ∀ n : ℕ, (n : ℝ) ≤ (I n : ℝ) + (E n : ℝ) + Real.sqrt (B n + 5))
    (hB : Tendsto (fun n => B n / (n : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => (I n : ℝ) / n) atTop (𝓝 1) := by
  have h := density_transfer B I E hI hE hbound hB.isBoundedUnder_le
  rw [hB.limsup_eq, Real.sqrt_zero, sub_zero] at h
  have hupper : ∀ᶠ n : ℕ in atTop, (I n : ℝ) / n ≤ 1 :=
    Eventually.of_forall (rate_le_one hI)
  have hlower : ∀ᶠ n : ℕ in atTop, 0 ≤ (I n : ℝ) / n :=
    Eventually.of_forall (rate_nonneg I)
  exact tendsto_of_le_liminf_of_limsup_le h
    (limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) (rate_nonneg I)) hupper)
    (isBoundedUnder_of_eventually_le hupper)
    (isBoundedUnder_of_eventually_ge hlower)

end Secondgen.Admission.OZDIAsym.OddDensity

end
