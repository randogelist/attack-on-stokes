import CollatzMonks.CriticalResidue.Spine.Base

namespace CollatzMonks.CriticalResidue
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option exponentiation.threshold 100000

/-! Transport closed comparisons via symbolic cross-products in the naturals. -/
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def floor12 : ℝ := ((7580415892662249771641665 : ℕ) : ℝ) / 10^14294
def ordinary12 : ℝ := ((3790207946331124885820832 : ℕ) : ℝ) / 10^14294
def intervalFloor : ℝ := (3 : ℝ) / 2^38053

private theorem compare_quotes (p m k d : ℕ)
    (lo : 10^d < p * 2^m) (hi : p * 2^k < 3 * 10^d) :
    (1 : ℝ) / 2^m < (p : ℝ) / 10^d ∧
    (p : ℝ) / 10^d < (3 : ℝ) / 2^k := by
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast lo
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hi

theorem floor12_chain :
    (1 : ℝ) / 2^47401 < floor12 ∧ floor12 < intervalFloor :=
  compare_quotes 7580415892662249771641665 47401 38053 14294
    (by decide +kernel) (by decide +kernel)

theorem ordinary12_chain :
    (1 : ℝ) / 2^47402 < ordinary12 ∧ ordinary12 < intervalFloor :=
  compare_quotes 3790207946331124885820832 47402 38053 14294
    (by decide +kernel) (by decide +kernel)

theorem intervalFloor_pos : 0 < intervalFloor := by
  unfold intervalFloor
  positivity

private theorem drop_one (k : ℕ) :
    (1 : ℝ) / 2^k < 3 / 2^(k+1) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ, mul_comm (3:ℝ)]
  exact mul_lt_mul_of_pos_left (by norm_num : (2:ℝ) < 3) (by positivity)

theorem strict_dyadic : (1 : ℝ) / 2^38052 < intervalFloor :=
  drop_one 38052

theorem published_floors {δ : ℝ} (hd : intervalFloor ≤ δ) :
    (1 : ℝ) / 2^47401 < floor12 ∧ floor12 < δ ∧
    (1 : ℝ) / 2^47402 < ordinary12 ∧ ordinary12 < δ :=
  ⟨floor12_chain.1, floor12_chain.2.trans_le hd,
    ordinary12_chain.1, ordinary12_chain.2.trans_le hd⟩

theorem comparison_of_lower {d L : ℝ} (hL : 0 < L) (hl : L ≤ d) (hu : d ≤ 1) :
    product d ≤ 1-d ∧ 1-d ≤ product d / L^2 := by
  have hd : 0 ≤ d := hL.le.trans hl
  have hx : 0 ≤ 1-d := sub_nonneg.mpr hu
  have hs : d^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hd hu 2
  constructor
  · simpa only [product, one_mul] using mul_le_mul_of_nonneg_right hs hx
  · apply (le_div_iff₀ (pow_pos hL 2)).mpr
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL.le hl 2) hx

private theorem binary_comparison {d L : ℝ} (m : ℕ)
    (h : (1 : ℝ) / 2^m < L) (hl : L ≤ d) (hu : d ≤ 1) :
    product d / L^2 ≤ 2^(m*2) * product d := by
  have hp : (0 : ℝ) < 2^m := by positivity
  have hL : 0 < L := (one_div_pos.mpr hp).trans h
  have he : 1 ≤ (2:ℝ)^m * L := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hp).mp h).le
  have hsq : 1 ≤ ((2:ℝ)^m * L)^2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num) he 2
  have hx : 0 ≤ product d := mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hu)
  apply (div_le_iff₀ (pow_pos hL 2)).mpr
  calc
    product d = 1 * product d := (one_mul _).symm
    _ ≤ ((2:ℝ)^m * L)^2 * product d := mul_le_mul_of_nonneg_right hsq hx
    _ = 2^(m*2) * product d * L^2 := by rw [pow_mul, mul_pow]; ring

theorem comparison12 {δ : ℝ} (hd : intervalFloor ≤ δ) (hu : δ ≤ 1) :
    product δ ≤ 1-δ ∧ 1-δ ≤ product δ / floor12^2 ∧
    product δ / floor12^2 ≤ 2^94802 * product δ := by
  have hl := floor12_chain.2.le.trans hd
  have hp : 0 < floor12 := lt_trans (by positivity) floor12_chain.1
  obtain ⟨h₁,h₂⟩ := comparison_of_lower hp hl hu
  exact ⟨h₁,h₂,binary_comparison 47401 floor12_chain.1 hl hu⟩

/-- Keeping the factor three saves three more powers of two. -/
private theorem scale_three (k e : ℕ) (he : k*2 = e+3) :
    (1 : ℝ) / ((3 : ℝ) / 2^k)^2 ≤ 2^e := by
  rw [div_pow, div_div_eq_mul_div, one_mul, ← pow_mul, he, pow_add]
  apply (div_le_iff₀ (by positivity)).mpr
  exact mul_le_mul_of_nonneg_left (by norm_num : (2:ℝ)^3 ≤ 3^2) (by positivity)

theorem comparison_strong {δ : ℝ} (hd : intervalFloor ≤ δ) (hu : δ ≤ 1) :
    product δ ≤ 1-δ ∧ 1-δ ≤ product δ / intervalFloor^2 ∧
    product δ / intervalFloor^2 ≤ 2^76103 * product δ := by
  obtain ⟨h₁,h₂⟩ := comparison_of_lower intervalFloor_pos hd hu
  have hp : 0 ≤ product δ := mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hu)
  have he : 1 / intervalFloor^2 ≤ (2:ℝ)^76103 := scale_three 38053 76103 (by decide)
  refine ⟨h₁,h₂,?_⟩
  calc
    product δ / intervalFloor^2 = (1 / intervalFloor^2) * product δ := by
      rw [one_div, div_eq_mul_inv, mul_comm]
    _ ≤ 2^76103 * product δ := mul_le_mul_of_nonneg_right he hp

theorem root_of_positive {δ : ℝ} (hp : 0 < δ) :
    product δ = 0 ↔ δ = 1 := by
  unfold product
  constructor
  · intro hz
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hp.ne'))).symm
  · intro h
    rw [h, sub_self, mul_zero]

theorem root_iff {δ : ℝ} (hd : intervalFloor ≤ δ) :
    product δ = 0 ↔ δ = 1 :=
  root_of_positive (intervalFloor_pos.trans_le hd)

end
end CollatzMonks.CriticalResidue
