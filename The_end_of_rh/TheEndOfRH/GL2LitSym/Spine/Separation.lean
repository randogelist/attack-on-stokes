import TheEndOfRH.GL2LitSym.Spine.Grid
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.Compact

/-! The grid comparison with an explicit inverse power. The order and
the positive constant may depend on the given vector and its omissions. -/

set_option autoImplicit false

namespace R07GL2.GoodGrid

open Filter
open scoped Topology

/-- Every fixed exponential error with base below 3/4 fits in one quarter
of the gate for all sufficiently large stages. -/
theorem geometric_error {C ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 3/4) :
    ∀ᶠ n : ℕ in atTop, C * ρ^n ≤ gate n / 4 := by
  have hp : (0 : ℝ) < 3/4 := by norm_num
  have hratio : ρ / (3/4) < 1 := (div_lt_iff₀ hp).mpr (by simpa using hr)
  have hlim : Tendsto (fun n : ℕ => C * (ρ / (3/4))^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ hp.le) hratio).const_mul C
  have hsmall : ∀ᶠ n : ℕ in atTop, C * (ρ / (3/4))^n < 1/4 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))
  filter_upwards [hsmall] with n hn
  have h4 : (0 : ℝ) < 4 := by norm_num
  rw [div_pow, ← mul_div_assoc, div_lt_div_iff₀ (pow_pos hp n) h4, one_mul] at hn
  exact ((lt_div_iff₀ h4).mpr hn).le

/-- Convert the integer grid conditions to the two real endpoints. -/
theorem mesh_bounds {n k : ℕ} (hn : 0 < n) (hk : OnGrid n k) :
    1 / (n : ℝ) ≤ mesh n k ∧ mesh n k ≤ 1 / 4 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (2 : ℝ)^n := by positivity
  unfold mesh
  constructor
  · rw [div_le_div_iff₀ hn' hp, one_mul, mul_comm (k : ℝ)]
    exact_mod_cast hk.1
  · rw [div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 4), one_mul, mul_comm (k : ℝ)]
    exact_mod_cast hk.2

/-- Compactness supplies the constant once the order at zero is factored off. -/
theorem lower_of_unit {E u : ℝ → ℝ} {a : ℕ}
    (hcont : ContinuousOn u (Set.Icc (0 : ℝ) (1/4)))
    (hnz : ∀ t ∈ Set.Icc (0 : ℝ) (1/4), u t ≠ 0)
    (hfac : ∀ t ∈ Set.Icc (0 : ℝ) (1/4), E t = t^a * u t) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ k : ℕ, OnGrid n k →
      c / (n : ℝ)^a ≤ |E (mesh n k)| := by
  have hca : ContinuousOn (fun t => |u t|) (Set.Icc (0 : ℝ) (1/4)) := by
    simpa only [Real.norm_eq_abs] using hcont.norm
  obtain ⟨c, hc, hcu⟩ := isCompact_Icc.exists_forall_le' hca
    (fun t ht => abs_pos.mpr (hnz t ht))
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro k hk
  obtain ⟨hlo, hhi⟩ := mesh_bounds (show 0 < n from hn) hk
  have hmem : mesh n k ∈ Set.Icc (0 : ℝ) (1/4) :=
    ⟨(by positivity : 0 ≤ 1 / (n : ℝ)).trans hlo, hhi⟩
  rw [hfac _ hmem, abs_mul, abs_pow, abs_of_nonneg hmem.1]
  calc
    c / (n : ℝ)^a = c * (1 / (n : ℝ))^a := by
      rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
    _ ≤ |u (mesh n k)| * (mesh n k)^a :=
      mul_le_mul (hcu _ hmem) (pow_le_pow_left₀ (by positivity) hlo a)
        (by positivity) (abs_nonneg _)
    _ = _ := mul_comm _ _

/-- An exponential gate is eventually below each fixed inverse power. -/
theorem gate_lt_inverse_power (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, gate n < 1 / (n : ℝ)^b := by
  have hs : Tendsto (fun n : ℕ => (n : ℝ)^b * gate n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one b (r := (3 / 4 : ℝ))
      (by norm_num) (by norm_num)
  have hsmall : ∀ᶠ n : ℕ in atTop, (n : ℝ)^b * gate n < 1 :=
    hs.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop 1, hsmall] with n hn h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  apply (lt_div_iff₀ (pow_pos hn' b)).mpr
  rw [mul_comm]
  exact h

/-- One spare power of the stage absorbs any fixed positive constant. -/
theorem inverse_power_margin {a b : ℕ} {c : ℝ} (hab : a < b) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 2 * (1 / (n : ℝ)^b) < c / (n : ℝ)^a := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / c)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop N] with n hn hNn
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := zero_lt_one.trans_le hx
  have hnc : 2 < (n : ℝ) * c := (div_lt_iff₀ hc).mp
    (hN.trans_le (by exact_mod_cast hNn))
  rw [← mul_div_assoc, mul_one]
  apply (div_lt_div_iff₀ (pow_pos hpos b) (pow_pos hpos a)).mpr
  calc
    2 * (n : ℝ)^a < ((n : ℝ) * c) * (n : ℝ)^a :=
      mul_lt_mul_of_pos_right hnc (pow_pos hpos a)
    _ = c * (n : ℝ)^(a+1) := by rw [pow_succ]; ring
    _ ≤ c * (n : ℝ)^b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (Nat.succ_le_of_lt hab)) hc.le

/-- Uniform in the grid coordinate. There is no common cutoff across vectors. -/
theorem eventually_polynomial {A : ℕ → ℝ → ℝ} {E : ℝ → ℝ} {a b : ℕ} {c : ℝ}
    (hab : a < b) (hc : 0 < c)
    (approx : ∀ᶠ n in atTop, ∀ k : ℕ, OnGrid n k →
      |A n (mesh n k) - E (mesh n k)| ≤ gate n / 4)
    (lower : ∀ᶠ n in atTop, ∀ k : ℕ, OnGrid n k →
      c / (n : ℝ)^a ≤ |E (mesh n k)|) :
    ∀ᶠ n in atTop, ∀ k : ℕ, OnGrid n k →
      gate n < 1 / (n : ℝ)^b ∧ 1 / (n : ℝ)^b < |A n (mesh n k)| := by
  filter_upwards [gate_lt_inverse_power b, inverse_power_margin hab hc,
    approx, lower] with n hg hm ha he
  intro k hk
  refine ⟨hg, ?_⟩
  have sep := hm.trans_le (he k hk)
  by_contra! hsmall
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp (ha k hk)
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hsmall
  have hh : |E (mesh n k)| ≤ 1 / (n : ℝ)^b + gate n / 4 :=
    abs_le.mpr ⟨by linarith only [ha₂, hs₁], by linarith only [ha₁, hs₂]⟩
  linarith only [hh, sep, hg, gate_pos n]

end R07GL2.GoodGrid
