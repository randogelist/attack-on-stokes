import CollatzDeltaOne.AveragedPrefixes.Spine.Definitions

/-!
Scalar consequences and limit formulas for the progression defect.
The two limit arguments use normalized proportions. No rate of convergence
and no independence between the two proportions are required.
-/
namespace CollatzDeltaOne.AveragedPrefixes
open Filter Topology
set_option autoImplicit false

theorem defect_floor_mul {δ : ℝ} (h : (3 : ℝ) / 2^38053 ≤ δ) :
    (3 : ℝ) ≤ 2^38053 * δ := by
  have hp : (0 : ℝ) < 2^38053 := pow_pos (by norm_num) _
  exact ((div_le_iff₀ hp).mp h).trans_eq (mul_comm δ _)

private theorem square_floor {k δ : ℝ} (h : 3 ≤ k * δ) (h1 : δ ≤ 1) :
    9 * (1 - δ) ≤ k^2 * (δ^2 * (1 - δ)) := by
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have hs : (3 : ℝ)^2 ≤ (k * δ)^2 := by
    rw [pow_two, pow_two]
    exact mul_le_mul h h h3 (h3.trans h)
  calc
    9 * (1 - δ) = (3 : ℝ)^2 * (1 - δ) := by norm_num
    _ ≤ (k * δ)^2 * (1 - δ) :=
      mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h1)
    _ = k^2 * (δ^2 * (1 - δ)) := by rw [mul_pow, mul_assoc]

theorem sharp_defect_bound {δ : ℝ} (h : 3 ≤ (2 : ℝ)^38053 * δ) (h1 : δ ≤ 1) :
    9 * (1 - δ) ≤ (2 : ℝ)^76106 * (δ^2 * (1 - δ)) := by
  have hp := square_floor h h1
  rw [← pow_mul] at hp
  exact hp

theorem defect_bound {δ : ℝ} (h : 3 ≤ (2 : ℝ)^38053 * δ) (h1 : δ ≤ 1) :
    0 ≤ 1 - δ ∧ 1 - δ ≤ (2 : ℝ)^94464 * (δ^2 * (1 - δ)) := by
  have hm := sub_nonneg.mpr h1
  have hd : 0 ≤ δ^2 * (1 - δ) := mul_nonneg (sq_nonneg δ) hm
  have he : (2 : ℝ)^76106 ≤ 2^94464 :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : (76106 : ℕ) ≤ 94464)
  refine ⟨hm, ?_⟩
  calc
    1 - δ ≤ 9 * (1 - δ) := le_mul_of_one_le_left hm (by norm_num)
    _ ≤ (2 : ℝ)^76106 * (δ^2 * (1 - δ)) := sharp_defect_bound h h1
    _ ≤ (2 : ℝ)^94464 * (δ^2 * (1 - δ)) := mul_le_mul_of_nonneg_right he hd

theorem defect_zero_iff {δ : ℝ} (h : 3 ≤ (2 : ℝ)^38053 * δ) (h1 : δ ≤ 1) :
    δ^2 * (1 - δ) = 0 ↔ δ = 1 := by
  constructor
  · intro h0
    have hu := (defect_bound h h1).2
    rw [h0, mul_zero] at hu
    exact le_antisymm h1 (sub_nonpos.mp hu)
  · intro hd
    rw [hd, sub_self, mul_zero]

theorem defect_tendsto {a r : ℕ → ℝ} {δ : ℝ}
    (ha : Tendsto a atTop (𝓝 δ)) (hr : Tendsto r atTop (𝓝 δ)) :
    Tendsto (fun n => a n ^ 2 * (1 - r n)) atTop (𝓝 (δ^2 * (1 - δ))) := by
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  exact (ha.pow 2).mul (hOne.sub hr)

theorem centered_defect_tendsto {r : ℕ → ℝ} {δ : ℝ}
    (h1 : δ ≤ 1) (hr : Tendsto r atTop (𝓝 (δ / 2))) :
    Tendsto (fun n => 4 * r n ^ 2 * max (1 - 2 * r n) 0)
      atTop (𝓝 (δ^2 * (1 - δ))) := by
  have hc : ∀ c : ℝ, Tendsto (fun _ : ℕ => c) atTop (𝓝 c) :=
    fun _ => tendsto_const_nhds
  have hp := ((hc 4).mul (hr.pow 2)).mul (((hc 1).sub ((hc 2).mul hr)).max (hc 0))
  have he : 4 * (δ / 2)^2 * max (1 - 2 * (δ / 2)) 0 = δ^2 * (1 - δ) := by
    rw [show 2 * (δ / 2) = δ by ring, max_eq_left (sub_nonneg.mpr h1)]
    ring
  rw [he] at hp
  exact hp

end CollatzDeltaOne.AveragedPrefixes
