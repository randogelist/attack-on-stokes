import FourierBase
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Positive definiteness of the two-variable Fourier correction.
Expand the Gaussian cross term as an infinite series. Each coefficient
is a nonnegative scalar times a sum of two squares. -/
noncomputable section
namespace Peng.Fourier
open Finset

private theorem cos_square (s : Finset ℕ) (u θ : ℕ → ℝ) :
    0 ≤ ∑ a ∈ s, ∑ b ∈ s, u a * u b * Real.cos (θ b - θ a) := by
  have eq :
      (∑ a ∈ s, ∑ b ∈ s, u a * u b * Real.cos (θ b - θ a)) =
        (∑ a ∈ s, u a * Real.cos (θ a))^2 +
        (∑ a ∈ s, u a * Real.sin (θ a))^2 := by
    simp only [sq, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [Real.cos_sub]
    ring
  rw [eq]
  positivity

private theorem gauss_cos (s : Finset ℕ) (u t θ : ℕ → ℝ) :
    0 ≤ ∑ a ∈ s, ∑ b ∈ s,
      u a * u b * (Real.exp (-2*(t b - t a)^2/9) * Real.cos (θ b - θ a)) := by
  let w (a : ℕ) := u a * Real.exp (-2*(t a)^2/9)
  let k (a b : ℕ) := w a * w b * Real.cos (θ b - θ a)
  let term (a b n : ℕ) := k a b * (((4/9:ℝ)*(t a*t b))^n / n.factorial)
  have series (a b : ℕ) :
      HasSum (term a b) (u a * u b *
        (Real.exp (-2*(t b - t a)^2/9) * Real.cos (θ b - θ a))) := by
    have hh := (NormedSpace.expSeries_div_hasSum_exp ((4/9:ℝ)*(t a*t b))).mul_left (k a b)
    rw [← Real.exp_eq_exp_ℝ] at hh
    rw [show -2*(t b - t a)^2/9 =
        -2*(t a)^2/9 + -2*(t b)^2/9 + (4/9:ℝ)*(t a*t b) by ring,
      Real.exp_add,Real.exp_add]
    convert hh using 1 <;> try rfl
    unfold k w
    ring
  have H := hasSum_sum (s := s) (fun a _ => hasSum_sum (s := s) (fun b _ => series a b))
  apply H.nonneg
  intro n
  let f (a : ℕ) := w a * (t a)^n
  calc
    0 ≤ ((4/9:ℝ)^n / n.factorial) *
        ∑ a ∈ s, ∑ b ∈ s, f a * f b * Real.cos (θ b - θ a) :=
      mul_nonneg (by positivity) (cos_square s f θ)
    _ = _ := by
      simp only [mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      unfold f term k
      rw [mul_pow,mul_pow]
      ring

theorem P_nonneg {rows : Rows} (hw : ∀ w ∈ rows, 0 ≤ w.1) (N : ℕ) (x : ℕ → ℝ) :
    0 ≤ P rows N x := by
  induction rows with
  | nil => simp [P,corr,F,S]
  | cons w tail ih =>
    let θ (a : ℕ) := w.2.1 * Real.log a + w.2.2 * coord x a
    have h := mul_nonneg (hw w (by simp))
      (gauss_cos (Icc 1 N) (mass x) (coord x) θ)
    have ih' := ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
    refine le_of_le_of_eq (add_nonneg h ih') ?_
    simp only [P,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [show θ b - θ a = w.2.1 * (Real.log b - Real.log a) +
        w.2.2 * (coord x b - coord x a) by unfold θ; ring]
    simp only [corr,F,S,List.map_cons,List.sum_cons]
    ring

end Peng.Fourier
