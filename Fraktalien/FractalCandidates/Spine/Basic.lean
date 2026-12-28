import Mathlib

/-!
Shared definitions. Index n in Lean corresponds to j = n+1 in the text.
S n is the sum starting at n, so the remaining tail is S (n+1).
The real Dirichlet series starts at 2 and is used only for s ≥ 5.
-/
noncomputable section
open Filter Topology Set
namespace FractalCandidates

def A (s : ℕ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 2)⁻¹ ^ s
def S (n : ℕ) : ℝ := A (2*n+5)
def w (n : ℕ) : ℝ := S n - S (n+1)

abbrev Bits := ℕ → Fin 2
def k (a : Bits) : ℝ := ∑' n, w n * (a n : ℝ)
def K : Set ℝ := Set.range k
def sumset (m : ℕ) : Set ℝ :=
  Set.range (fun x : Fin m → K => ∑ i, (x i : ℝ))

structure ScaleSpec : Prop where
  pos : ∀ n, 0 < S n
  lower : ∀ n, 3 * S (n+1) < w n
  upper : ∀ n, w n < 4 * S (n+1)
  decreasing : StrictAnti (fun n => w n / S (n+1))
  asymp : Tendsto (fun n => (4 : ℝ)^n * S n) atTop (𝓝 (1/32 : ℝ))

namespace ScaleSpec
variable (h : ScaleSpec)
include h

theorem wpos (n : ℕ) : 0 < w n := by
  linarith [h.pos (n+1), h.lower n]

theorem vanishes : Tendsto S atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹) (by norm_num : (4 : ℝ)⁻¹ < 1)).mul h.asymp
  have he (n : ℕ) : (4 : ℝ)⁻¹ ^ n * (4^n * S n) = S n := by
    rw [inv_pow, inv_mul_cancel_left₀ (by positivity : (4 : ℝ)^n ≠ 0)]
  simpa only [he, zero_mul] using ht

theorem shifted_asymp :
    Tendsto (fun n => (4 : ℝ)^n * S (n+1)) atTop (𝓝 (1/128 : ℝ)) := by
  have t := (h.asymp.comp (tendsto_add_atTop_nat 1)).div_const (4 : ℝ)
  simp only [Function.comp_def, pow_succ] at t
  convert t using 1
  · ext n
    ring
  · norm_num

theorem weight_asymp :
    Tendsto (fun n => (4 : ℝ)^n * w n) atTop (𝓝 (3/128 : ℝ)) := by
  simpa only [w, mul_sub, show (1/32 : ℝ) - 1/128 = 3/128 by norm_num] using
    h.asymp.sub h.shifted_asymp

theorem ratio_limit :
    Tendsto (fun n => w n / S (n+1)) atTop (𝓝 3) := by
  have hl := h.weight_asymp.div h.shifted_asymp (by norm_num)
  convert hl using 1
  · ext n
    exact (mul_div_mul_left _ _ (by positivity : (4 : ℝ)^n ≠ 0)).symm
  · norm_num

theorem tail (n : ℕ) : HasSum (fun k : ℕ => w (k+n)) (S n) := by
  have tel (m : ℕ) : (∑ i ∈ Finset.range m, w (i+n)) = S n - S (m+n) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, w, Nat.succ_add]
      ring
  have hs : Summable (fun k => w (k+n)) :=
    summable_of_sum_range_le (c := S n) (fun k => (h.wpos _).le) fun m => by
      rw [tel]
      exact sub_le_self _ (h.pos _).le
  apply (Summable.hasSum_iff_tendsto_nat hs).2
  simp_rw [tel]
  simpa only [Function.comp_def, sub_zero] using
    (tendsto_const_nhds (x := S n)).sub (h.vanishes.comp (tendsto_add_atTop_nat n))

theorem total : HasSum w (S 0) := by simpa using h.tail 0

end ScaleSpec
end FractalCandidates

end
