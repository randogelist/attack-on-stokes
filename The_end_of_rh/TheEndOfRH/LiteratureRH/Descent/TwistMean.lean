import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.SumCoeff

/-! Discrete partial summation for pure imaginary powers.
The only input for the cancellation theorem is a vanishing ordinary mean. -/
set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.TwistMean
open Filter Finset
open scoped Topology

def S (a : ℕ → ℂ) (n : ℕ) : ℂ := ∑ k ∈ range n, a (k+1)

theorem sum_eq (a : ℕ → ℂ) (n : ℕ) : S a n = ∑ k ∈ Icc 1 n, a k := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have h : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext k
      simp only [mem_insert, mem_Icc]
      omega
    rw [h, sum_insert (by simp), ← ih]
    simp only [S, sum_range_succ, add_comm]

theorem parts (a w : ℕ → ℂ) (n : ℕ) :
    S (fun k => a k * w k) n =
      S a n * w (n+1) + S (fun k => S a k * (w k - w (k+1))) n := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have step (b : ℕ → ℂ) : S b (n+1) = S b n + b (n+1) := by
      simp only [S, sum_range_succ]
    rw [step, ih, step a, step (fun k => S a k * (w k - w (k+1))), step a]
    ring

theorem difference (z : ℂ) (hz : z.re = 0) {n : ℕ} (hn : 0 < n) :
    ‖(n : ℂ) ^ z - ((n+1 : ℕ) : ℂ) ^ z‖ ≤ ‖z‖ / (n : ℝ) := by
  by_cases h : z = 0
  · simp [h]
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ z
  let d : ℝ → ℂ := fun x => z * (x : ℂ) ^ (z-1)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd : ∀ x ∈ Set.Icc (n : ℝ) (n+1 : ℝ),
      HasDerivWithinAt f (d x) (Set.Icc (n : ℝ) (n+1 : ℝ)) x :=
    fun x hx => (hasDerivAt_ofReal_cpow_const (hn'.trans_le hx.1).ne' h).hasDerivWithinAt
  have hb : ∀ x ∈ Set.Ico (n : ℝ) (n+1 : ℝ), ‖d x‖ ≤ ‖z‖ / (n : ℝ) := by
    intro x hx
    dsimp [d]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hn'.trans_le hx.1),
      Complex.sub_re, hz, Complex.one_re, zero_sub, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hn' hx.1
  have ht := norm_image_sub_le_of_norm_deriv_le_segment' hd hb ((n : ℝ)+1)
    ⟨by linarith, le_rfl⟩
  rw [norm_sub_rev]
  simpa [f] using ht

theorem mean_zero (a : ℕ → ℂ) (ha : Tendsto (fun n => S a n / n) atTop (𝓝 0))
    (z : ℂ) (hz : z.re = 0) :
    Tendsto (fun n => S (fun k => a k * (k : ℂ) ^ z) n / n) atTop (𝓝 0) := by
  let w : ℕ → ℂ := fun k => (k : ℂ) ^ z
  let b : ℕ → ℂ := fun k => S a k * (w k - w (k+1))
  have hb : Tendsto b atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hu := ha.norm.mul_const ‖z‖
    rw [norm_zero, zero_mul] at hu
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
    filter_upwards [eventually_gt_atTop 0] with k hk
    change ‖S a k * (w k - w (k+1))‖ ≤ ‖S a k / (k : ℂ)‖ * ‖z‖
    rw [norm_mul, norm_div, Complex.norm_natCast, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (difference z hz hk) (norm_nonneg _)
  have hc : Tendsto (fun n => S b n / n) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => b (n+1)) atTop (𝓝 0) :=
      hb.comp (tendsto_add_atTop_nat 1)
    simpa only [S, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      div_eq_mul_inv, mul_comm] using ht.cesaro_smul
  have ht : Tendsto (fun n => S a n * w (n+1) / n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hw (n : ℕ) : ‖w (n+1)‖ = 1 := by
      unfold w
      rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), hz, Real.rpow_zero]
    simpa only [norm_div, norm_mul, hw, mul_one, norm_zero] using ha.norm
  have hd := ht.add hc
  rw [zero_add] at hd
  refine hd.congr fun n => ?_
  change S a n * w (n+1) / n + S b n / n = S (fun k => a k * w k) n / n
  simp only [parts a w n, add_div, b]

#print axioms difference
#print axioms mean_zero
end TheEndOfRH.LiteratureRH.Descent.TwistMean
