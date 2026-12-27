import GGHGaussianEmporer.Spine.Cutoff
import GGHGaussianEmporer.Spine.Rotation

/-! Transport of the signed cutoff statistic to the mixed second moment. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace GGHGaussianEmporer.Observation
open Rotation

private theorem mixed_limit {u : ℕ → Bool → Bool → Bool → ℝ}
    {v : Bool → Bool → Bool → ℝ}
    (h : ∀ a b c, Tendsto (fun n => u n a b c) atTop (𝓝 (v a b c))) :
    Tendsto (fun n => mixed (u n)) atTop (𝓝 (mixed v)) := by
  have hr (c : Bool) :=
    (((h false false c).sub (h true false c)).sub (h false true c)).add (h true true c)
  exact (hr false).sub (hr true)

private theorem mixed_bound (u : Bool → Bool → Bool → ℝ) (C : ℝ)
    (hu : ∀ a b c, ‖u a b c‖ ≤ C) : ‖mixed u ^ 2‖ ≤ (8 * C)^2 := by
  have h (a b c : Bool) : -C ≤ u a b c ∧ u a b c ≤ C :=
    abs_le.mp (by simpa only [Real.norm_eq_abs] using hu a b c)
  have hr (c : Bool) :
      |u false false c - u true false c - u false true c + u true true c| ≤ 4 * C := by
    obtain ⟨hl, hu'⟩ := h false false c
    obtain ⟨il, iu⟩ := h true false c
    obtain ⟨jl, ju⟩ := h false true c
    obtain ⟨kl, ku⟩ := h true true c
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hm : |mixed u| ≤ 8 * C := by
    obtain ⟨lo, hi⟩ := abs_le.mp (hr false)
    obtain ⟨lo', hi'⟩ := abs_le.mp (hr true)
    unfold mixed
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hm 2

variable {X Ω : Type*} {A B : Set X} [MeasurableSpace Ω]

/-- At each corner the same independent copies are used. The third false
corner is at the first positive angle and true is at angle zero. -/
def square (d : Cutoff.Data X A B) (s : Ω → Bool → Bool → Bool → X)
    (n : ℕ) (x : Ω) : ℝ :=
  mixed (fun a b c => d.stat n (s x a b c)) ^ 2

theorem limit {μ : Measure Ω} [IsFiniteMeasure μ]
    {full : ℝ} {V : ℕ → ℝ} (law : Law μ full V)
    (d : Cutoff.Data X A B) (k : ℕ) (hk : 0 < k)
    (s : Ω → Bool → Bool → Bool → X)
    (align : ∀ (x : Ω) (a b c : Bool), Cutoff.binary A B (s x a b c) =
      (law.corners k (if c then 0 else 1) x a b : ℝ))
    (meas : ∀ n, AEStronglyMeasurable (square d s n) μ) :
    Tendsto (fun n => ∫ x, square d s n x ∂μ) atTop (𝓝 (V k)) := by
  obtain ⟨C, hC⟩ := Cutoff.uniform_bound d
  rw [← law.step_eq k hk 0 hk]
  refine tendsto_integral_of_dominated_convergence (fun _ => (8 * C)^2) meas
    (integrable_const _) ?_ ?_
  · intro n
    exact Eventually.of_forall fun x => mixed_bound
      (fun a b c => d.stat n (s x a b c)) C (fun a b c => hC n (s x a b c))
  · refine Eventually.of_forall ?_
    intro x
    let u : ℕ → Bool → Bool → Bool → ℝ := fun n a b c => d.stat n (s x a b c)
    let w : Bool → Bool → Bool → ℤ :=
      fun a b c => law.corners k (if c then 0 else 1) x a b
    have hc : ∀ a b c, Tendsto (fun n => u n a b c) atTop (𝓝 (w a b c : ℝ)) := by
      intro a b c
      have hh := Cutoff.pointwise d (s x a b c)
      rw [align x a b c] at hh
      exact hh
    have hm := (mixed_limit (u := u) (v := fun a b c => (w a b c : ℝ)) hc).pow 2
    rw [mixed_cast w] at hm
    exact hm

end GGHGaussianEmporer.Observation
