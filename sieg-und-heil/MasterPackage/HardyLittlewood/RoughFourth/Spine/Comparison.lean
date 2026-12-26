import MasterPackage.HardyLittlewood.RoughFourth.Spine.Rows
import MasterPackage.HardyLittlewood.RoughFourth.Spine.UpperLimit

/-!
# Quantitative transfer at fixed j

The constants are independent of j and X. The starting X may depend on j.
No estimate on the actual prime-pair correlation is part of AnalyticInputs.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace MasterPackage.HardyLittlewood.RoughFourth

def AnalyticInputs (h : ℕ) (S : ℝ) : Prop :=
  ∃ M C : ℝ, 0 ≤ M ∧ 0 < C ∧
    ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop, RowBounds h j X S M (C / (j : ℝ))

def excess (h : ℕ) (S : ℝ) (j : ℕ) : ℝ := limsup (centered h S j) atTop

def deviation (h : ℕ) (S : ℝ) : ℝ :=
  limsup (fun X => |pairError h S X|) atTop

def UpperTest (h : ℕ) (S : ℝ) : Prop := liminf (excess h S) atTop ≤ 0

private theorem scale_small {C : ℝ} (hC : 0 < C) :
    ∀ᶠ j : ℕ in atTop, 1 ≤ j ∧ 0 < C / (j : ℝ) ∧ 6 * (C / (j : ℝ)) ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (6 * C)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)] with j hj hj1
  have hj0 : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hjN : (N : ℝ) ≤ j := by exact_mod_cast hj
  refine ⟨hj1, div_pos hC hj0, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hj0, one_mul]
  exact hN.le.trans hjN

variable {h : ℕ} {S : ℝ}

/-- Select a single sufficiently large accuracy to establish boundedness.
No diagonal choice of j as a function of X occurs here. -/
theorem AnalyticInputs.count_bounded (H : AnalyticInputs h S) :
    ∃ B : ℝ, ∀ᶠ X : ℕ in atTop, countMean h X ≤ B := by
  obtain ⟨M, C, _, hC, hr⟩ := H
  obtain ⟨j, ⟨hj, hpos, hsmall⟩, rows⟩ := ((scale_small hC).and hr).exists
  refine ⟨S + (M + 1), ?_⟩
  filter_upwards [rows, eventually_ge_atTop (4 : ℕ), eventually_ge_atTop h] with X r hX hh
  have hz : |countMean h X - countMean h X| ≤ C / (j : ℝ) := by
    simpa only [sub_self, abs_zero] using hpos.le
  have hb := (abs_le.mp (r.error_bound hj hX hh hsmall hz)).2
  linarith only [hb]

/-- (130) at fixed accuracy. A single bound on the error follows as well. -/
theorem AnalyticInputs.comparison (H : AnalyticInputs h S) :
    (∃ B : ℝ, ∀ᶠ X : ℕ in atTop, |pairError h S X| ≤ B) ∧
    (∃ K' : ℝ, 0 ≤ K' ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      |centered h S j X - (pairError h S X)^2| ≤ K' / (j : ℝ)) := by
  obtain ⟨B, hb⟩ := H.count_bounded
  have hlog := logMean_sub_countMean hb
  obtain ⟨M, C, hM, hC, hr⟩ := H
  let c := 6 * C * (4 * (M + 1) + 1)
  have both : ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      |pairError h S X| ≤ M + 1 ∧
      |centered h S j X - (pairError h S X)^2| ≤ c / (j : ℝ) := by
    filter_upwards [scale_small hC, hr] with j hj rows
    obtain ⟨hj₁, hpos, hsmall⟩ := hj
    filter_upwards [rows, eventually_ge_atTop (4 : ℕ), eventually_ge_atTop h,
      Metric.tendsto_nhds.1 hlog _ hpos] with X r hX hh hc
    rw [Real.dist_eq, sub_zero] at hc
    refine ⟨r.error_bound hj₁ hX hh hsmall hc.le, ?_⟩
    calc
      _ ≤ (6 * (C / (j : ℝ))) * (4 * (M + 1) + 1) := r.fourth hj₁ hX hh hsmall hc.le
      _ = c / (j : ℝ) := by unfold c; ring
  constructor
  · obtain ⟨j, hj⟩ := both.exists
    exact ⟨M + 1, hj.mono fun _ hx => hx.1⟩
  · exact ⟨c, by unfold c; positivity, both.mono fun _ hj => hj.mono fun _ hx => hx.2⟩

/-- (131) with the inner upper limit at a fixed j. -/
theorem AnalyticInputs.rate (H : AnalyticInputs h S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
      |excess h S j - (deviation h S)^2| ≤ C / (j : ℝ) := by
  obtain ⟨hd, C, hC, hgap⟩ := H.comparison
  exact ⟨C, hC, limsup_sq_gap (centered h S) (pairError h S) C hd hgap⟩

theorem AnalyticInputs.limit (H : AnalyticInputs h S) :
    Tendsto (excess h S) atTop (𝓝 ((deviation h S)^2)) :=
  tendsto_limsup_sq (centered h S) (pairError h S) H.comparison.1 H.comparison.2

theorem AnalyticInputs.test_iff_log (H : AnalyticInputs h S) :
    UpperTest h S ↔ Tendsto (logMean h) atTop (𝓝 S) := by
  have he : UpperTest h S ↔ Tendsto (pairError h S) atTop (𝓝 0) :=
    upperLimit_iff_tendsto_zero (centered h S) (pairError h S) H.comparison.1 H.comparison.2
  have hs : Tendsto (fun _ : ℕ => S) atTop (𝓝 S) := tendsto_const_nhds
  rw [he]
  constructor
  · intro hm
    simpa only [pairError, sub_add_cancel, zero_add] using hm.add hs
  · intro hm
    change Tendsto (fun X : ℕ => logMean h X - S) atTop (𝓝 0)
    simpa only [sub_self] using hm.sub hs

theorem AnalyticInputs.test_iff_count (H : AnalyticInputs h S) :
    UpperTest h S ↔ Tendsto (countMean h) atTop (𝓝 S) :=
  H.test_iff_log.trans (logMean_iff_countMean h S)

end MasterPackage.HardyLittlewood.RoughFourth
