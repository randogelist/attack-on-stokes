import Mathlib

/-!
# From a uniform energy error to the upper test

The inner limit is always taken in X with j fixed. No common threshold
in X is needed. The proofs use eventual bounds on real sequences to keep
the infima defining their upper limits in the conditionally complete case.
-/

open Filter Topology

namespace MasterPackage.HardyLittlewood.RoughFourth

private theorem upperLimit_inf (u : ℕ → ℝ) :
    limsup u atTop = sInf {b : ℝ | ∀ᶠ n : ℕ in atTop, u n ≤ b} := by
  rfl

private theorem upperLimit_le_of_bounds {u : ℕ → ℝ} {a b : ℝ}
    (ha : ∀ᶠ n : ℕ in atTop, a ≤ u n)
    (hb : ∀ᶠ n : ℕ in atTop, u n ≤ b) :
    limsup u atTop ≤ b := by
  rw [upperLimit_inf]
  refine csInf_le ?_ hb
  refine ⟨a, ?_⟩
  intro c hc
  change ∀ᶠ n : ℕ in atTop, u n ≤ c at hc
  obtain ⟨n, hn, hn'⟩ := (ha.and hc).exists
  exact hn.trans hn'

private theorem eventual_of_upperLimit_lt {u : ℕ → ℝ} {a : ℝ}
    (hu : ∃ b : ℝ, ∀ᶠ n : ℕ in atTop, u n ≤ b)
    (hlt : limsup u atTop < a) :
    ∀ᶠ n : ℕ in atTop, u n ≤ a := by
  by_contra h
  apply hlt.not_ge
  rw [upperLimit_inf]
  refine le_csInf hu ?_
  intro b hb
  change ∀ᶠ n : ℕ in atTop, u n ≤ b at hb
  by_contra! hba
  exact h (hb.mono fun _ hn => hn.trans hba.le)

private theorem upperLimit_sq_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ 2 ≤ b ^ 2 := by
  have hsum : 0 ≤ b + a := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) hsum]

private theorem upperLimit_sq_strict {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    a ^ 2 < b ^ 2 := by
  have hsum : 0 < b + a := by linarith
  nlinarith [mul_pos (sub_pos.mpr hab) hsum]

/-- Comparison at a single accuracy, with the original absolute error. -/
theorem limsup_sq_gap_of_eventually (g d : ℕ → ℝ) (δ : ℝ)
    (hd : ∃ B : ℝ, ∀ᶠ X : ℕ in atTop, |d X| ≤ B)
    (h : ∀ᶠ X : ℕ in atTop, |g X - (d X) ^ 2| ≤ δ) :
    |limsup g atTop - (limsup (fun X => |d X|) atTop) ^ 2| ≤ δ := by
  let D := limsup (fun X => |d X|) atTop
  have hD : 0 ≤ D := by
    change 0 ≤ limsup (fun X => |d X|) atTop
    rw [upperLimit_inf]
    refine le_csInf hd ?_
    intro b hb
    change ∀ᶠ X : ℕ in atTop, |d X| ≤ b at hb
    obtain ⟨X, hX⟩ := hb.exists
    exact (abs_nonneg _).trans hX
  have hb : ∀ᶠ X : ℕ in atTop,
      (d X) ^ 2 - δ ≤ g X ∧ g X ≤ (d X) ^ 2 + δ := by
    filter_upwards [h] with X hX
    rw [abs_le] at hX
    constructor <;> linarith [hX.1, hX.2]
  have hg : ∃ B : ℝ, ∀ᶠ X : ℕ in atTop, g X ≤ B := by
    obtain ⟨B, hB⟩ := hd
    refine ⟨B ^ 2 + δ, ?_⟩
    filter_upwards [hb, hB] with X hX hBX
    have hs := upperLimit_sq_mono (abs_nonneg _) hBX
    rw [sq_abs] at hs
    linarith [hX.2]
  have hlo : D ^ 2 - δ ≤ limsup g atTop := by
    rw [upperLimit_inf]
    refine le_csInf hg ?_
    intro a ha
    change ∀ᶠ X : ℕ in atTop, g X ≤ a at ha
    have hsq : ∀ᶠ X : ℕ in atTop, |d X| ^ 2 ≤ a + δ := by
      filter_upwards [ha, hb] with X haX hbX
      rw [sq_abs]
      linarith [hbX.1]
    obtain ⟨X, hX⟩ := hsq.exists
    have hpos : 0 ≤ a + δ := (sq_nonneg _).trans hX
    have hroot : D ≤ Real.sqrt (a + δ) := by
      apply upperLimit_le_of_bounds (u := fun n => |d n|)
        (a := 0) (Eventually.of_forall fun _ => abs_nonneg _)
      filter_upwards [hsq] with n hn
      by_contra! hlt
      have hs := upperLimit_sq_strict (Real.sqrt_nonneg _) hlt
      rw [Real.sq_sqrt hpos] at hs
      exact (not_lt_of_ge hn) hs
    have hs := upperLimit_sq_mono hD hroot
    rw [Real.sq_sqrt hpos] at hs
    linarith
  have hhi : limsup g atTop ≤ D ^ 2 + δ := by
    by_contra! hlt
    have hpos : 0 ≤ limsup g atTop - δ := by linarith [sq_nonneg D]
    have hr : D < Real.sqrt (limsup g atTop - δ) := by
      by_contra! hle
      have hs := upperLimit_sq_mono (Real.sqrt_nonneg _) hle
      rw [Real.sq_sqrt hpos] at hs
      linarith
    obtain ⟨a, ha, ha'⟩ := exists_between hr
    have hev : ∀ᶠ X : ℕ in atTop, |d X| ≤ a :=
      eventual_of_upperLimit_lt (u := fun X => |d X|) hd ha
    have hgb : limsup g atTop ≤ a ^ 2 + δ := by
      apply upperLimit_le_of_bounds (a := -δ)
      · filter_upwards [hb] with X hX
        linarith [hX.1, sq_nonneg (d X)]
      · filter_upwards [hb, hev] with X hX haX
        have hs := upperLimit_sq_mono (abs_nonneg _) haX
        rw [sq_abs] at hs
        linarith [hX.2]
    have hs := upperLimit_sq_strict (hD.trans ha.le) ha'
    rw [Real.sq_sqrt hpos] at hs
    linarith
  change |limsup g atTop - D ^ 2| ≤ δ
  rw [abs_le]
  constructor <;> linarith

/-- The bound in (131), preserving the same constant C. -/
theorem limsup_sq_gap (G : ℕ → ℕ → ℝ) (d : ℕ → ℝ) (C : ℝ)
    (hd : ∃ B : ℝ, ∀ᶠ X : ℕ in atTop, |d X| ≤ B)
    (hgap : ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      |G j X - (d X) ^ 2| ≤ C / (j : ℝ)) :
    ∀ᶠ j : ℕ in atTop,
      |limsup (G j) atTop - (limsup (fun X => |d X|) atTop) ^ 2| ≤ C / (j : ℝ) := by
  filter_upwards [hgap] with j hj
  exact limsup_sq_gap_of_eventually (G j) d (C / (j : ℝ)) hd hj

/-- The inner upper limits converge as the prescribed accuracy increases. -/
theorem tendsto_limsup_sq (G : ℕ → ℕ → ℝ) (d : ℕ → ℝ)
    (hd : ∃ B : ℝ, ∀ᶠ X : ℕ in atTop, |d X| ≤ B)
    (happrox : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      |G j X - (d X) ^ 2| ≤ C / (j : ℝ)) :
    Tendsto (fun j => limsup (G j) atTop) atTop
      (𝓝 ((limsup (fun X => |d X|) atTop) ^ 2)) := by
  obtain ⟨C, hC, hgap⟩ := happrox
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  filter_upwards [limsup_sq_gap G d C hd hgap, eventually_ge_atTop N] with j hj hjN
  have hscale : C / ε < (j : ℝ) := hN.trans_le (by exact_mod_cast hjN)
  have hjpos := lt_of_le_of_lt (div_nonneg hC hε.le) hscale
  rw [Real.dist_eq]
  apply lt_of_le_of_lt hj
  apply (div_lt_iff₀ hjpos).2
  simpa only [mul_comm] using (div_lt_iff₀ hε).1 hscale

/-- The upper test in (131) is equivalent to convergence of the error to zero. -/
theorem upperLimit_iff_tendsto_zero (G : ℕ → ℕ → ℝ) (d : ℕ → ℝ)
    (hd : ∃ B : ℝ, ∀ᶠ X : ℕ in atTop, |d X| ≤ B)
    (happrox : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      |G j X - (d X) ^ 2| ≤ C / (j : ℝ)) :
    liminf (fun j => limsup (G j) atTop) atTop ≤ 0 ↔ Tendsto d atTop (𝓝 0) := by
  rw [(tendsto_limsup_sq G d hd happrox).liminf_eq]
  constructor
  · intro hs
    have hz : limsup (fun X => |d X|) atTop = 0 := by
      by_contra hn
      exact (not_lt_of_ge hs) (sq_pos_of_ne_zero hn)
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hh : limsup (fun X => |d X|) atTop < ε / 2 := by
      rw [hz]
      linarith
    filter_upwards [eventual_of_upperLimit_lt (u := fun X => |d X|) hd hh] with X hX
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt hX (by linarith)
  · intro h
    have habs : Tendsto (fun X => |d X|) atTop (𝓝 0) := by
      simpa only [abs_zero] using h.abs
    rw [habs.limsup_eq]
    norm_num

end MasterPackage.HardyLittlewood.RoughFourth
