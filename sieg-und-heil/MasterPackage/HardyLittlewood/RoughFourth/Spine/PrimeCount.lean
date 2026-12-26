import MasterPackage.HardyLittlewood.RoughFourth.Spine.Calibration

/-!
# The ordinary dyadic prime-pair count

For fixed h and X ≥ max 2 h, both primes in a counted pair belong to
(X, 3X]. Their logarithms can therefore be compared term by term with
log X. Both directions of the limit comparison use only this bound.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped BigOperators

namespace MasterPackage.HardyLittlewood.RoughFourth

/-- The number of prime pairs with first entry in (X, 2X], scaled by log² X/X. -/
def countMean (h X : ℕ) : ℝ :=
  mean2 X (fun n => primeInd n * primeInd (n + h))

theorem countMean_eq_card (h X : ℕ) :
    countMean h X = ((Real.log (X : ℝ)) ^ 2 / (X : ℝ)) *
      (((Finset.Ioc X (2 * X)).filter (fun n => n.Prime ∧ (n + h).Prime)).card : ℝ) := by
  unfold countMean mean2
  congr 1
  calc
    _ = ∑ n ∈ Finset.Ioc X (2 * X), if n.Prime ∧ (n + h).Prime then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro n _
      by_cases hp : n.Prime <;> by_cases hq : (n + h).Prime <;> simp [primeInd, hp, hq]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp

private theorem pairLog_pos {X : ℕ} (hX : 2 ≤ X) : 0 < Real.log (X : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (show 1 < X by omega)

private theorem pairLog_range {X n : ℕ} (hX : 2 ≤ X) (hn : X ≤ n) (hn' : n ≤ 3 * X) :
    Real.log (X : ℝ) ≤ Real.log (n : ℝ) ∧
      Real.log (n : ℝ) ≤ Real.log (X : ℝ) + Real.log 3 := by
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hxn : (X : ℝ) ≤ n := by exact_mod_cast hn
  have hn3 : (n : ℝ) ≤ (X : ℝ) * 3 := by
    exact_mod_cast (show n ≤ X * 3 by omega)
  refine ⟨Real.log_le_log hx hxn, ?_⟩
  rw [← Real.log_mul hx.ne' (by norm_num : (3 : ℝ) ≠ 0)]
  exact Real.log_le_log (hx.trans_le hxn) hn3

private theorem primePair_log_bounds {h X n : ℕ} (hX : 2 ≤ X) (hh : h ≤ X)
    (hn : n ∈ Finset.Ioc X (2 * X)) :
    (Real.log (X : ℝ)) ^ 2 * (primeInd n * primeInd (n + h)) ≤
      primeLog n * primeLog (n + h) ∧
    primeLog n * primeLog (n + h) ≤
      (Real.log (X : ℝ) + Real.log 3) ^ 2 * (primeInd n * primeInd (n + h)) := by
  by_cases hp : n.Prime
  · by_cases hq : (n + h).Prime
    · obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ioc.mp hn
      have h₁ := pairLog_range (n := n) hX hn₁.le (by omega)
      have h₂ := pairLog_range (n := n + h) hX (by omega) (by omega)
      have hL := (pairLog_pos hX).le
      simp only [primeLog, primeInd, if_pos hp, if_pos hq, mul_one, pow_two]
      exact ⟨mul_le_mul h₁.1 h₂.1 hL (hL.trans h₁.1),
        mul_le_mul h₁.2 h₂.2 (hL.trans h₂.1) ((hL.trans h₁.1).trans h₁.2)⟩
    · simp [primeLog, primeInd, hq]
  · simp [primeLog, primeInd, hp]

/-- Finite comparison before taking the limit at a fixed shift. -/
theorem countMean_logMean_bounds (h X : ℕ) (hX : 2 ≤ X) (hh : h ≤ X) :
    countMean h X ≤ logMean h X ∧
    logMean h X ≤ (1 + Real.log 3 / Real.log (X : ℝ)) ^ 2 * countMean h X := by
  let c := ∑ n ∈ Finset.Ioc X (2 * X), primeInd n * primeInd (n + h)
  let t := ∑ n ∈ Finset.Ioc X (2 * X), primeLog n * primeLog (n + h)
  have hlo : (Real.log (X : ℝ)) ^ 2 * c ≤ t := by
    unfold c t
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ hn => (primePair_log_bounds hX hh hn).1
  have hhi : t ≤ (Real.log (X : ℝ) + Real.log 3) ^ 2 * c := by
    unfold c t
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ hn => (primePair_log_bounds hX hh hn).2
  have hprod : (1 + Real.log 3 / Real.log (X : ℝ)) * Real.log (X : ℝ) =
      Real.log (X : ℝ) + Real.log 3 := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ (pairLog_pos hX).ne']
  change (Real.log (X : ℝ)) ^ 2 / (X : ℝ) * c ≤ t / (X : ℝ) ∧
    t / (X : ℝ) ≤ (1 + Real.log 3 / Real.log (X : ℝ)) ^ 2 *
      ((Real.log (X : ℝ)) ^ 2 / (X : ℝ) * c)
  constructor
  · calc
      _ = (Real.log (X : ℝ)) ^ 2 * c / (X : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hlo (Nat.cast_nonneg X)
  · calc
      _ ≤ (Real.log (X : ℝ) + Real.log 3) ^ 2 * c / (X : ℝ) :=
        div_le_div_of_nonneg_right hhi (Nat.cast_nonneg X)
      _ = _ := by rw [← hprod]; ring

private theorem primePair_ratio_tendsto :
    Tendsto (fun X : ℕ => (1 + Real.log 3 / Real.log (X : ℝ)) ^ 2) atTop (𝓝 1) := by
  have hn : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hn
  have hc : Tendsto (fun _ : ℕ => Real.log 3) atTop (𝓝 (Real.log 3)) := tendsto_const_nhds
  have hz : Tendsto (fun X : ℕ => Real.log 3 / Real.log (X : ℝ)) atTop (𝓝 0) :=
    hc.div_atTop hl
  have ho : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [add_zero, one_pow] using (ho.add hz).pow 2

/-- Boundedness of the normalized ordinary count suffices to discard the log error. -/
theorem logMean_sub_countMean {h : ℕ} {S : ℝ} (hb : ∀ᶠ X : ℕ in atTop, countMean h X ≤ S) :
    Tendsto (fun X => logMean h X - countMean h X) atTop (𝓝 0) := by
  let r : ℕ → ℝ := fun X => (1 + Real.log 3 / Real.log (X : ℝ)) ^ 2
  have hr : Tendsto r atTop (𝓝 1) := primePair_ratio_tendsto
  have ho : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hs : Tendsto (fun _ : ℕ => S) atTop (𝓝 S) := tendsto_const_nhds
  have he : Tendsto (fun X => (r X - 1) * S) atTop (𝓝 0) := by
    simpa only [sub_self, zero_mul] using (hr.sub ho).mul hs
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hb, eventually_ge_atTop (2 : ℕ), eventually_ge_atTop h,
    Metric.tendsto_nhds.1 he ε hε] with X hbX hX hh heX
  obtain ⟨hlo, hhi⟩ := countMean_logMean_bounds h X hX hh
  have hrX : 0 ≤ r X - 1 := by
    have hu : 0 ≤ Real.log 3 / Real.log (X : ℝ) :=
      div_nonneg (Real.log_nonneg (by norm_num)) (pairLog_pos hX).le
    unfold r
    nlinarith [sq_nonneg (Real.log 3 / Real.log (X : ℝ))]
  rw [Real.dist_eq, sub_zero, abs_lt] at heX
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hlo)]
  calc
    _ ≤ (r X - 1) * countMean h X := by
      rw [sub_mul, one_mul]
      exact sub_le_sub hhi le_rfl
    _ ≤ (r X - 1) * S := mul_le_mul_of_nonneg_left hbX hrX
    _ < ε := heX.2

private theorem primePair_eventually_bounded {f : ℕ → ℝ} {S : ℝ}
    (hf : Tendsto f atTop (𝓝 S)) : ∀ᶠ X : ℕ in atTop, f X ≤ S + 1 := by
  filter_upwards [Metric.tendsto_nhds.1 hf 1 zero_lt_one] with X hX
  rw [Real.dist_eq, abs_lt] at hX
  linarith [hX.2]

/-- A fixed-gap log-weighted asymptotic is equivalent to its ordinary count version. -/
theorem logMean_iff_countMean (h : ℕ) (S : ℝ) :
    Tendsto (logMean h) atTop (𝓝 S) ↔ Tendsto (countMean h) atTop (𝓝 S) := by
  constructor
  · intro hm
    have hb : ∀ᶠ X : ℕ in atTop, countMean h X ≤ S + 1 := by
      filter_upwards [primePair_eventually_bounded hm, eventually_ge_atTop (2 : ℕ),
        eventually_ge_atTop h] with X hbX hX hh
      exact (countMean_logMean_bounds h X hX hh).1.trans hbX
    have hd := logMean_sub_countMean hb
    have ht : Tendsto (fun X => logMean h X - (logMean h X - countMean h X))
        atTop (𝓝 (S - 0)) := hm.sub hd
    simpa only [sub_sub_cancel, sub_zero] using ht
  · intro hm
    have hd := logMean_sub_countMean (primePair_eventually_bounded hm)
    have ht : Tendsto (fun X => logMean h X - countMean h X + countMean h X)
        atTop (𝓝 (0 + S)) := hd.add hm
    simpa only [sub_add_cancel, zero_add] using ht

end MasterPackage.HardyLittlewood.RoughFourth
