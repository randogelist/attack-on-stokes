import Mathlib

set_option autoImplicit false

namespace UniversalRHTransfer

open Filter

/-- The upper rate in (87), stated without division at index zero. -/
def Sublog (D : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, D j ≤ ε * Real.log ((j : ℝ) + 1)

/-- An exponential bound in the index gives a polynomial bound in the dyadic scale. -/
def PolyCap (μ : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, μ j ≤ Real.exp (C * (j : ℝ))

def SmallOften (μ : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ μ j ≤ ε * Real.log ((j : ℝ) + 1)

def SubquadraticOften (D : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ D j ≤ ε * (j : ℝ) ^ 2

private theorem index_log_le (j : ℕ) : Real.log ((j : ℝ) + 1) ≤ (j : ℝ) := by
  have hp : 0 < (j : ℝ) + 1 := by positivity
  simpa using Real.log_le_sub_one_of_pos hp

private theorem index_log_pos {j : ℕ} (hj : 1 ≤ j) : 0 < Real.log ((j : ℝ) + 1) := by
  have h : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  exact Real.log_pos (by linarith)

private theorem sublog_witness {D : ℕ → ℝ} (h : Sublog D)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ j : ℕ, N ≤ j ∧ 1 ≤ j ∧ D j ≤ ε * Real.log ((j : ℝ) + 1) :=
  ((eventually_ge_atTop N).and ((eventually_ge_atTop (1 : ℕ)).and (h ε hε))).exists

/-- Under eventual nonnegativity the one-sided upper rate is equivalent to a limit. -/
theorem sublog_iff_tendsto {D : ℕ → ℝ} (hD : ∀ᶠ j in atTop, 0 ≤ D j) :
    Sublog D ↔ Tendsto (fun j : ℕ => D j / Real.log ((j : ℝ) + 1)) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    filter_upwards [h (ε / 2) (half_pos hε), hD, eventually_ge_atTop (1 : ℕ)] with j hj hd hj1
    have hp := index_log_pos hj1
    change dist (D j / Real.log ((j : ℝ) + 1)) (0 : ℝ) < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hd hp.le)]
    exact lt_of_le_of_lt ((div_le_iff₀ hp).mpr hj) (half_lt_self hε)
  · intro h ε hε
    filter_upwards [h ε hε, hD, eventually_ge_atTop (1 : ℕ)] with j hj hd hj1
    have hp := index_log_pos hj1
    change dist (D j / Real.log ((j : ℝ) + 1)) (0 : ℝ) < ε at hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hd hp.le)] at hj
    exact (div_le_iff₀ hp).mp hj.le

/-- A fixed upper bound on the positive indices implies the rate in (87). -/
theorem sublog_of_bound {D : ℕ → ℝ} {B : ℝ}
    (h : ∀ j, 1 ≤ j → D j ≤ B) : Sublog D := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (B / ε))
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop (1 : ℕ)] with j hj hj1
  have hnj : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have he : Real.exp (B / ε) ≤ (j : ℝ) + 1 := by linarith
  have hl := Real.log_le_log (Real.exp_pos (B / ε)) he
  rw [Real.log_exp] at hl
  rw [mul_comm ε]
  exact (h j hj1).trans ((div_le_iff₀ hε).mp hl)

/-- The three rate consequences of (87) used in (88) and in quadratic exclusion. -/
theorem rates_of_sublog {D μ : ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (hcomp : ∀ j, 1 ≤ j → μ j ≤ C * D j) (h : Sublog D) :
    PolyCap μ ∧ SmallOften μ ∧ SubquadraticOften D := by
  refine ⟨⟨C, hc, ?_⟩, ?_, ?_⟩
  · filter_upwards [h 1 one_pos, eventually_ge_atTop (1 : ℕ)] with j hj hj1
    rw [one_mul] at hj
    calc
      μ j ≤ C * D j := hcomp j hj1
      _ ≤ C * (j : ℝ) := mul_le_mul_of_nonneg_left (hj.trans (index_log_le j)) hc.le
      _ ≤ C * (j : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      _ ≤ Real.exp (C * (j : ℝ)) := Real.add_one_le_exp _
  · intro ε hε N
    obtain ⟨j, hj, hj1, hd⟩ := sublog_witness h (div_pos hε hc) N
    refine ⟨j, hj, ?_⟩
    calc
      μ j ≤ C * D j := hcomp j hj1
      _ ≤ C * (ε / C * Real.log ((j : ℝ) + 1)) := mul_le_mul_of_nonneg_left hd hc.le
      _ = ε * Real.log ((j : ℝ) + 1) := by
        rw [← mul_assoc, mul_comm C, div_mul_cancel₀ ε hc.ne']
  · intro ε hε N
    obtain ⟨j, hj, hj1, hd⟩ := sublog_witness h hε N
    have h1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hsq : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
      simpa [pow_two] using mul_le_mul_of_nonneg_left h1 (zero_le_one.trans h1)
    exact ⟨j, hj, hd.trans (mul_le_mul_of_nonneg_left ((index_log_le j).trans hsq) hε.le)⟩

/-- Positive-index witnesses avoid the degenerate comparison at zero. -/
theorem no_quadratic {D : ℕ → ℝ} (h : SubquadraticOften D) {c : ℝ} (hc : 0 < c)
    (hg : ∀ᶠ j : ℕ in atTop, c * (j : ℝ) ^ 2 ≤ D j) : False := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hg
  obtain ⟨j, hj, hd⟩ := h (c / 2) (half_pos hc) (max N 1)
  have hj1 : 1 ≤ j := (le_max_right N 1).trans hj
  have hjp : 0 < j := lt_of_lt_of_le Nat.zero_lt_one hj1
  have hsq : 0 < (j : ℝ) ^ 2 := by positivity
  have hlt := mul_lt_mul_of_pos_right (half_lt_self hc) hsq
  exact (not_le_of_gt hlt) ((hN j ((le_max_left N 1).trans hj)).trans hd)

end UniversalRHTransfer
