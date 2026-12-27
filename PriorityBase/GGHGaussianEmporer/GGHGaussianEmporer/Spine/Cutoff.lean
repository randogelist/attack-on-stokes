import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
BX10–BX14. Scalar part of the cutoff argument.
The PDE comparison, running maximum formula, and estimates on discarded
triads are inputs. A is the joint input survival event, B the survival
event of the mixed datum on the same window.
-/

open Filter MeasureTheory
open scoped Topology

noncomputable section
namespace GGHGaussianEmporer.Cutoff

variable {Ω : Type*} {A B : Set Ω}

/-- BX10. Scalar consequence of a failed bootstrap, with L = log N. -/
theorem log_obstruction {C₀ C₁ γ L D : ℝ} (h₀ : 0 < C₀) (h₁ : 0 < C₁)
    (h : 1 / 2 ≤ C₀ * Real.exp (-(2 * γ * L) + C₁ * D)) :
    (2 * γ * L + Real.log (1 / 2) - Real.log C₀) / C₁ ≤ D := by
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) h
  rw [Real.log_mul h₀.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  apply (div_le_iff₀ h₁).mpr
  rw [mul_comm D C₁]
  linarith

/-! BX11. Gate bounds and stopping. -/

def chi (x : ℝ) : ℝ := min 1 (max 0 (2 - x))

theorem chi_bounds (x : ℝ) : 0 ≤ chi x ∧ chi x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem chi_of_small {x : ℝ} (hx : x ≤ 1) : chi x = 1 :=
  min_eq_left (le_trans (by linarith : 1 ≤ 2 - x) (le_max_right _ _))

theorem chi_of_large {x : ℝ} (hx : 2 ≤ x) : chi x = 0 := by
  unfold chi
  rw [max_eq_left (by linarith : 2 - x ≤ 0), min_eq_right zero_le_one]

theorem gate_of_bounded {v b : ℕ → ℝ} {M : ℝ}
    (hb : Tendsto b atTop atTop) (hv : ∀ᶠ n in atTop, v n ≤ M) :
    ∀ᶠ n in atTop, chi (v n / b n) = 1 := by
  filter_upwards [hv, hb.eventually (eventually_ge_atTop M),
    hb.eventually (eventually_gt_atTop 0)] with n hvn hMn hbn
  apply chi_of_small
  exact (div_le_iff₀ hbn).mpr (by simpa using hvn.trans hMn)

/-- The scale separation compares the critical lower bound with the
upper bound that would hold below twice the smooth norm threshold. -/
theorem gate_of_breakdown {v b D L : ℕ → ℝ} {K c C : ℝ}
    (hK : 0 ≤ K) (hb : ∀ n, 0 < b n) (hv : ∀ n, 0 ≤ v n)
    (hupper : ∀ᶠ n in atTop, D n ≤ K * (v n) ^ 2)
    (hlower : ∀ᶠ n in atTop, c * L n - C ≤ D n)
    (hsep : ∀ᶠ n in atTop, K * (2 * b n) ^ 2 < c * L n - C) :
    ∀ᶠ n in atTop, chi (v n / b n) = 0 := by
  filter_upwards [hupper, hlower, hsep] with n hu hl hs
  apply chi_of_large
  apply (le_div_iff₀ (hb n)).mpr
  by_contra hn
  have h := lt_of_not_ge hn
  have hsquare : (v n) ^ 2 ≤ (2 * b n) ^ 2 :=
    pow_le_pow_left₀ (hv n) h.le 2
  exact (not_lt_of_ge (hl.trans (hu.trans (mul_le_mul_of_nonneg_left hsquare hK)))) hs

def triple (g : Fin 3 → ℕ → ℝ) (n : ℕ) : ℝ := g 0 n * g 1 n * g 2 n

theorem triple_bounds {g : Fin 3 → ℕ → ℝ}
    (hg : ∀ i n, 0 ≤ g i n ∧ g i n ≤ 1) (n : ℕ) :
    0 ≤ triple g n ∧ triple g n ≤ 1 := by
  have aux {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
      0 ≤ a * b ∧ a * b ≤ 1 := by
    refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
    exact (mul_le_of_le_one_right ha.1 hb.2).trans ha.2
  exact aux (aux (hg 0 n) (hg 1 n)) (hg 2 n)

theorem triple_open {g : Fin 3 → ℕ → ℝ}
    (hg : ∀ i, ∀ᶠ n in atTop, g i n = 1) :
    ∀ᶠ n in atTop, triple g n = 1 := by
  filter_upwards [hg 0, hg 1, hg 2] with n h₀ h₁ h₂
  simp [triple, h₀, h₁, h₂]

theorem triple_shut {g : Fin 3 → ℕ → ℝ} (i : Fin 3)
    (hg : ∀ᶠ n in atTop, g i n = 0) :
    ∀ᶠ n in atTop, triple g n = 0 := by
  filter_upwards [hg] with n hn
  unfold triple
  fin_cases i
  · change g 0 n = 0 at hn
    rw [hn, zero_mul, zero_mul]
  · change g 1 n = 0 at hn
    rw [hn, mul_zero, zero_mul]
  · change g 2 n = 0 at hn
    rw [hn, mul_zero]

theorem eventually_saturated {L M E : ℕ → ℝ} {κ c C : ℝ}
    (hL : Tendsto L atTop atTop) (hκ : 2 * κ < c)
    (hlower : ∀ᶠ n in atTop, c * L n - C ≤ M n)
    (hstop : ∀ n, 2 * (κ * L n) ≤ M n → E n = (3 / 2) * (κ * L n)) :
    ∀ᶠ n in atTop, E n = (3 / 2) * (κ * L n) := by
  have hpos : 0 < c - 2 * κ := by linarith
  filter_upwards [hlower, hL.eventually (eventually_ge_atTop (C / (c - 2 * κ)))]
    with n hn hlarge
  apply hstop
  have hmul := (div_le_iff₀ hpos).mp hlarge
  rw [mul_comm (L n), sub_mul, mul_assoc] at hmul
  linarith

/-- BX12. The two error estimates are needed only at positive gate.
Here cap = (3/2) T, e = mixed error and f = discarded transfer. -/
theorem signed_error {g raw E cap e f : ℝ} (hcap : 0 < cap)
    (hg : 0 ≤ g ∧ g ≤ 1) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h : 0 < g → |raw - E| ≤ e + f) :
    |g * (raw / cap) - g * (E / cap)| ≤ (e + f) / cap := by
  rw [← mul_sub, ← sub_div, abs_mul, abs_of_nonneg hg.1,
    abs_div, abs_of_pos hcap]
  rcases hg.1.eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    exact div_nonneg (add_nonneg he hf) hcap.le
  · exact (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hcap.le) hg.2).trans
      (div_le_div_of_nonneg_right (h hp) hcap.le)

/-- The sign of the truncated transfer is unrestricted. A gate is
eventually one on A, and eventually zero outside A. Stopped energy is
bounded along a four-survivor trajectory and saturates its cap on A ∖ B. -/
structure Data (Ω : Type*) (A B : Set Ω) where
  gate : ℕ → Ω → ℝ
  stopped : ℕ → Ω → ℝ
  stat : ℕ → Ω → ℝ
  cap : ℕ → ℝ
  err : ℕ → ℝ
  cap_pos : ∀ n, 0 < cap n
  cap_grows : Tendsto cap atTop atTop
  gate_bounds : ∀ n x, 0 ≤ gate n x ∧ gate n x ≤ 1
  gate_in : ∀ x ∈ A, ∀ᶠ n in atTop, gate n x = 1
  gate_out : ∀ x ∉ A, ∀ᶠ n in atTop, gate n x = 0
  stop_bounds : ∀ n x, 0 ≤ stopped n x ∧ stopped n x ≤ cap n
  stop_bounded : ∀ x ∈ A, x ∈ B → ∃ K : ℝ, ∀ᶠ n in atTop, stopped n x ≤ K
  stop_full : ∀ x ∈ A, x ∉ B → ∀ᶠ n in atTop, stopped n x = cap n
  approx : ∀ n x, |stat n x - gate n x * (stopped n x / cap n)| ≤ err n
  err_zero : Tendsto err atTop (𝓝 0)

/-! BX13. Exact pointwise and finite-measure limits. -/

def binary (A B : Set Ω) : Ω → ℝ :=
  (A \ B).indicator (fun _ => (1 : ℝ))

def mainTerm (d : Data Ω A B) (n : ℕ) (x : Ω) : ℝ :=
  d.gate n x * (d.stopped n x / d.cap n)

theorem main_bounds (d : Data Ω A B) (n : ℕ) (x : Ω) :
    0 ≤ mainTerm d n x ∧ mainTerm d n x ≤ 1 := by
  have h₀ := (d.gate_bounds n x).1
  have h₁ := (d.gate_bounds n x).2
  have hs := d.stop_bounds n x
  have hp := d.cap_pos n
  have hr := div_nonneg hs.1 hp.le
  have hq : d.stopped n x / d.cap n ≤ 1 :=
    (div_le_iff₀ hp).mpr (by simpa using hs.2)
  exact ⟨mul_nonneg h₀ hr, (mul_le_of_le_one_right h₀ hq).trans h₁⟩

theorem main_limit (d : Data Ω A B) (x : Ω) :
    Tendsto (fun n => mainTerm d n x) atTop (𝓝 (binary A B x)) := by
  by_cases ha : x ∈ A
  · by_cases hb : x ∈ B
    · obtain ⟨K, hK⟩ := d.stop_bounded x ha hb
      have hzero : binary A B x = 0 := by simp [binary, Set.indicator, hb]
      have hlim : Tendsto (fun n => K / d.cap n) atTop (𝓝 0) := by
        have hi : Tendsto (fun n => (d.cap n)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp d.cap_grows
        have hc : Tendsto (fun _ : ℕ => K) atTop (𝓝 K) := tendsto_const_nhds
        simpa only [div_eq_mul_inv, mul_zero] using hc.mul hi
      rw [hzero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun n => (main_bounds d n x).1) ?_
      filter_upwards [hK, d.gate_in x ha] with n hn hg
      rw [mainTerm, hg, one_mul]
      exact div_le_div_of_nonneg_right hn (d.cap_pos n).le
    · have htarget : binary A B x = 1 := by simp [binary, Set.indicator, ha, hb]
      rw [htarget]
      have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      refine hc.congr' ?_
      filter_upwards [d.gate_in x ha, d.stop_full x ha hb] with n hg he
      simp [mainTerm, hg, he, (d.cap_pos n).ne']
  · have htarget : binary A B x = 0 := by simp [binary, Set.indicator, ha]
    rw [htarget]
    have hc : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    refine hc.congr' ?_
    filter_upwards [d.gate_out x ha] with n hg
    simp [mainTerm, hg]

theorem pointwise (d : Data Ω A B) (x : Ω) :
    Tendsto (fun n => d.stat n x) atTop (𝓝 (binary A B x)) := by
  have hlo := (main_limit d x).sub d.err_zero
  have hhi := (main_limit d x).add d.err_zero
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
  · intro n
    have h := (abs_le.mp (d.approx n x)).1
    change mainTerm d n x - d.err n ≤ d.stat n x
    unfold mainTerm
    linarith
  · intro n
    have h := (abs_le.mp (d.approx n x)).2
    change d.stat n x ≤ mainTerm d n x + d.err n
    unfold mainTerm
    linarith

theorem uniform_bound (d : Data Ω A B) :
    ∃ C : ℝ, ∀ n x, ‖d.stat n x‖ ≤ C := by
  have he : ∀ᶠ n in atTop, d.err n < 1 :=
    d.err_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  let M := ∑ k ∈ Finset.range N, |d.err k|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2 + M, fun n x => ?_⟩
  have herr : d.err n ≤ 1 + M := by
    by_cases hn : N ≤ n
    · exact (hN n hn).le.trans (by linarith)
    · have hsmall : |d.err n| ≤ M := Finset.single_le_sum
        (fun k _ => abs_nonneg (d.err k)) (Finset.mem_range.mpr (lt_of_not_ge hn))
      linarith [le_abs_self (d.err n)]
  have hs : |d.stat n x - mainTerm d n x| ≤ d.err n := d.approx n x
  have hb := main_bounds d n x
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hs).1, hb.1],
    by linarith [(abs_le.mp hs).2, hb.2]⟩

section Integration

variable [MeasurableSpace Ω]

theorem expectation (d : Data Ω A B) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hmeas : ∀ n, AEStronglyMeasurable (d.stat n) μ) :
    Tendsto (fun n => ∫ x, d.stat n x ∂μ) atTop
      (𝓝 (∫ x, binary A B x ∂μ)) := by
  obtain ⟨C, hC⟩ := uniform_bound d
  exact tendsto_integral_of_dominated_convergence (fun _ => C) hmeas
    (integrable_const C) (fun n => Eventually.of_forall (hC n))
    (Eventually.of_forall (pointwise d))

/-- BX14. First approximate in the cell basis at one fixed cutoff.
The dominating function may depend on the cutoff. -/
theorem spatial_expectation (d : Data Ω A B) (μ : Measure Ω)
    (finiteStat : ℕ → ℕ → Ω → ℝ) (n : ℕ) (bound : Ω → ℝ)
    (hint : Integrable bound μ)
    (hmeas : ∀ j, AEStronglyMeasurable (finiteStat n j) μ)
    (hdom : ∀ j, ∀ᵐ x ∂μ, ‖finiteStat n j x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => finiteStat n j x) atTop (𝓝 (d.stat n x))) :
    Tendsto (fun j => ∫ x, finiteStat n j x ∂μ) atTop
      (𝓝 (∫ x, d.stat n x ∂μ)) :=
  tendsto_integral_of_dominated_convergence bound hmeas hint hdom hlim

/-- An iterated limit, without any exchange of the two indices. -/
theorem iterated_expectation (d : Data Ω A B) (μ : Measure Ω) [IsFiniteMeasure μ]
    (finiteStat : ℕ → ℕ → Ω → ℝ) (bound : ℕ → Ω → ℝ)
    (hstat : ∀ n, AEStronglyMeasurable (d.stat n) μ)
    (hint : ∀ n, Integrable (bound n) μ)
    (hmeas : ∀ n j, AEStronglyMeasurable (finiteStat n j) μ)
    (hdom : ∀ n j, ∀ᵐ x ∂μ, ‖finiteStat n j x‖ ≤ bound n x)
    (hlim : ∀ n, ∀ᵐ x ∂μ, Tendsto (fun j => finiteStat n j x) atTop (𝓝 (d.stat n x))) :
    ∃ L : ℕ → ℝ, (∀ n, Tendsto (fun j => ∫ x, finiteStat n j x ∂μ)
        atTop (𝓝 (L n))) ∧
      Tendsto L atTop (𝓝 (∫ x, binary A B x ∂μ)) :=
  ⟨fun n => ∫ x, d.stat n x ∂μ,
    fun n => spatial_expectation d μ finiteStat n (bound n) (hint n)
      (hmeas n) (hdom n) (hlim n), expectation d μ hstat⟩

end Integration
end GGHGaussianEmporer.Cutoff
end

