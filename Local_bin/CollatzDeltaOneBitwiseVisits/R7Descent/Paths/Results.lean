-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Entrance

/-! Descent below every diverging threshold in natural density, with a uniform
finite estimate and control throughout the ordinary trajectory. -/

@[expose] public section
namespace CollatzLocal
open Finset Power Filter Topology
open scoped Classical

private theorem expose_count {P Q : ℕ → Prop} [DecidablePred Q]
    (h : Tendsto (proportion P) atTop (𝓝 1)) (e : ∀ x, P x ↔ Q x) :
    Tendsto (fun N : ℕ => ((#{x ∈ range N | Q x}) : ℝ) / N) atTop (𝓝 1) := by
  refine h.congr' (Eventually.of_forall fun N => ?_)
  unfold proportion
  have eq : (range N).filter P = (range N).filter Q := filter_congr fun x _ => e x
  rw [eq]

/-- For every finite sample and every chosen cutoff, a bound on the starts that
miss either the target or the path and time estimates. -/
theorem controlled_descent (j N : ℕ) :
    2 ^ j * #{x ∈ range N | 0 < x ∧ ¬ ∃ t : ℕ, collatz^[t] x < 2 ^ (312 * j) ∧
        |Real.log (4 / 3) / 3 * t - Real.log x| ≤
          64 * (Real.log x / Nat.sqrt (2 ^ j)) + 2 ^ 23 * ((2 ^ j : ℕ) : ℝ) ^ 2 ∧
        ∀ i ≤ t, 0 < collatz^[i] x ∧
          |Real.log (collatz^[i] x) + Real.log (4 / 3) / 3 * i - Real.log x| ≤
            64 * (Real.log x / Nat.sqrt (2 ^ j)) + 2 ^ 23 * ((2 ^ j : ℕ) : ℝ) ^ 2}
      ≤ 2 ^ 40 * N :=
  controlled_finite j N

/-- A visit near the predicted time with all preceding heights controlled.
No monotonicity or lower growth rate is required of f. -/
theorem ordinary_profile (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun N : ℕ => ((#{x ∈ range N | 0 < (x : ℕ) ∧ ∃ t : ℕ,
      0 < collatz^[t] x ∧ (collatz^[t] x : ℝ) < f x ∧
      |Real.log (4 / 3) / 3 * t - Real.log x| ≤ ε * Real.log x ∧
      ∀ i ≤ t, 0 < collatz^[i] x ∧
        |Real.log (collatz^[i] x) + Real.log (4 / 3) / 3 * i - Real.log x| ≤
          ε * Real.log x}) : ℝ) / N)
        atTop (𝓝 1) :=
  by exact expose_count (via_density hf he) (fun _ => Iff.rfl)

/-- The first ordinary visit below f(x). The predicted time depends on the
logarithm of x/f(x), and the error is measured relative to log x. -/
theorem first_descent (f : ℕ → ℝ) (hf : Tendsto f atTop atTop)
    (hu : ∀ᶠ x in atTop, f x ≤ x) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun N : ℕ => ((#{x ∈ range N | 0 < (x : ℕ) ∧ ∃ t : ℕ,
      0 < collatz^[t] x ∧ (collatz^[t] x : ℝ) < f x ∧
      (∀ i < t, f x ≤ collatz^[i] x) ∧
      |Real.log (4 / 3) / 3 * t - (Real.log x - Real.log (f x))| ≤ ε * Real.log x + 1 ∧
      ∀ i ≤ t, 0 < collatz^[i] x ∧
        |Real.log (collatz^[i] x) + Real.log (4 / 3) / 3 * i - Real.log x| ≤
          ε * Real.log x}) : ℝ) / N)
        atTop (𝓝 1) :=
  by exact expose_count (entry_density hf hu he) (fun _ => Iff.rfl)

/-- Natural density one with the same ordinary deadline as the density bounds. -/
theorem fast_minimum (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    Tendsto (fun N : ℕ => ((#{x ∈ range N | 0 < (x : ℕ) ∧ ∃ t : ℕ,
      t ≤ ⌊10.42818 * Real.log x⌋₊ ∧ 0 < collatz^[t] x ∧ (collatz^[t] x : ℝ) < f x}) : ℝ) / N)
        atTop (𝓝 1) := by
  refine expose_count (by_landing (P := fun x : ℕ => 0 < (x : ℕ) ∧ ∃ t : ℕ,
    t ≤ ⌊10.42818 * Real.log x⌋₊ ∧ 0 < collatz^[t] x ∧ (collatz^[t] x : ℝ) < f x) ?_)
    (fun _ => Iff.rfl)
  filter_upwards [radius_small (show (0 : ℝ) < 10 ^ (-8 : ℤ) by norm_num)] with j hj
  filter_upwards [hj, hf.eventually (eventually_ge_atTop ((2 ^ (312 * j) : ℕ) : ℝ)),
    eventually_gt_atTop (0 : ℕ)] with x hx h1 h2
  intro h
  obtain ⟨_, t, hp, hl, ht, _⟩ := h.via (f := f) h2 h1 hx
  refine ⟨h2, t, Nat.le_floor ?_, hp, hl⟩
  have hc := mul_le_mul_of_nonneg_right speed_bounds.1 (Nat.cast_nonneg t)
  have hn := Real.log_natCast_nonneg x
  norm_num at ht
  linarith only [hc, hn, (abs_le.mp ht).2]

end CollatzLocal
end
