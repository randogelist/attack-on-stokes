import CollatzDeltaOne.BitwiseVisits.Spine.Clock
import CollatzDeltaOne.BitwiseVisits.Spine.Numbers

/-! The two cubic products have different finite numerators.
Only the deadline version uses the centered law. -/
namespace CollatzDeltaOne.BitwiseVisits
noncomputable section
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 100000

def defect (δ : ℝ) : ℝ := δ^2 * (1 - δ)

def eventualMiss (n : ℕ) : ℕ := n - apCount 3 2 n

def ordinaryProduct (n : ℕ) : ℝ :=
  (count n : ℝ)^2 * (eventualMiss n : ℝ) / (n : ℝ)^3

def excess (n : ℕ) : ℝ :=
  max 0 (2 * (misses n : ℝ) - n) / (n : ℝ)

def centeredProduct (n : ℕ) : ℝ :=
  4 * (hits n : ℝ)^2 * max 0 (2 * (misses n : ℝ) - n) / (n : ℝ)^3

def WX02 : Prop := liminf excess atTop = 0

theorem ordinary_limit {δ : ℝ} (hd : HasDensity δ) (hp : AllProgressions δ) :
    Tendsto ordinaryProduct atTop (𝓝 (defect δ)) := by
  have hc : Tendsto (fun n : ℕ => (count n : ℝ) / n) atTop (𝓝 δ) := hd
  have hm := (tendsto_const_nhds (x := (1:ℝ))).sub (hp 3 2 (by decide))
  refine ((hc.pow 2).mul hm).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  change ((count n : ℝ) / n)^2 * (1 - (apCount 3 2 n : ℝ) / n) = ordinaryProduct n
  unfold ordinaryProduct eventualMiss
  rw [Nat.cast_sub (apCount_le 3 2 n)]
  field_simp [hpos.ne'] <;> ring

private theorem excess_eq {n : ℕ} (hn : 0 < n) :
    max 0 (1 - 2 * ((hits n : ℝ) / n)) = excess n := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he : (misses n : ℝ) + hits n = n := by exact_mod_cast misses_add_hits n
  have ha : 1 - 2 * ((hits n : ℝ) / n) = (2 * (misses n : ℝ) - n) / n := by
    field_simp [hp.ne'] <;> linarith only [he]
  unfold excess
  rw [ha]
  rcases le_total 0 (2 * (misses n : ℝ) - n) with h | h
  · rw [max_eq_right h, max_eq_right (div_nonneg h hp.le)]
  · rw [max_eq_left h, max_eq_left (div_nonpos_of_nonpos_of_nonneg h hp.le), zero_div]

theorem excess_limit {δ : ℝ} (hu : δ ≤ 1) (h : CenteredLaw δ) :
    Tendsto excess atTop (𝓝 (1 - δ)) := by
  have hh := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := (2:ℝ))).mul (hits_limit h))
  have hm := (tendsto_const_nhds (x := (0:ℝ))).max hh
  rw [show 2 * (δ/2) = δ by ring, max_eq_right (sub_nonneg.mpr hu)] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact excess_eq hn

theorem centered_limit {δ : ℝ} (hu : δ ≤ 1) (h : CenteredLaw δ) :
    Tendsto centeredProduct atTop (𝓝 (defect δ)) := by
  have hh := (tendsto_const_nhds (x := (2:ℝ))).mul (hits_limit h)
  rw [show 2 * (δ/2) = δ by ring] at hh
  refine ((hh.pow 2).mul (excess_limit hu h)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  change (2 * ((hits n : ℝ) / n))^2 * excess n = centeredProduct n
  unfold excess centeredProduct
  field_simp [hp.ne'] <;> ring

theorem wx02_iff {δ : ℝ} (hu : δ ≤ 1) (h : CenteredLaw δ) :
    WX02 ↔ δ = 1 := by
  unfold WX02
  rw [(excess_limit hu h).liminf_eq, sub_eq_zero, eq_comm]

theorem positive_root {δ : ℝ} (hp : 0 < δ) :
    defect δ = 0 ↔ δ = 1 := by
  unfold defect
  rw [mul_eq_zero, or_iff_right (pow_ne_zero 2 hp.ne'), sub_eq_zero, eq_comm]

theorem zero_limit_iff {u : ℕ → ℝ} {δ : ℝ} (hp : 0 < δ)
    (ht : Tendsto u atTop (𝓝 (defect δ))) :
    Tendsto u atTop (𝓝 0) ↔ δ = 1 := by
  constructor
  · exact fun hz => (positive_root hp).mp (tendsto_nhds_unique ht hz)
  · intro he
    rw [(positive_root hp).mpr he] at ht
    exact ht

theorem quantitative {δ : ℝ} (hu : δ ≤ 1)
    (hl : (3:ℝ) / 2^38053 ≤ δ) :
    1 - δ ≤ factor * defect δ ∧ factor * defect δ ≤ 2^94474 * defect δ := by
  have h := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^38053)).mp hl
  have hm : (1:ℝ) ≤ ((2:ℝ)^38053 / 3) * δ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0:ℝ) < 3), one_mul, mul_comm]
    exact h
  have hs : (1:ℝ) ≤ factor * δ^2 := by
    rw [factor_sq, ← mul_pow]
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hm 2
  have hd : 0 ≤ defect δ := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu)
  refine ⟨?_, mul_le_mul_of_nonneg_right factor_lt.le hd⟩
  unfold defect
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sub_nonneg.mpr hu) hs

end
end CollatzDeltaOne.BitwiseVisits
