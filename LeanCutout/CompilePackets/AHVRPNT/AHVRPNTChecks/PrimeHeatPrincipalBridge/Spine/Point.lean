import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar point evaluation for a square-summable sequence

Finite Cauchy–Schwarz and the geometric sum give the disk bound.
The change of variable z = (s - 1) / s transfers it to the half-plane.
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

open Filter

private theorem geometric_factor (r : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, (r ^ n) ^ 2) * (1 - r ^ 2) = 1 - (r ^ N) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ r N]
    ring

/-- The finite point estimate includes the empty prefix and the closed disk. -/
theorem finite_point_energy (c : ℕ → ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, c n * z ^ n‖ ^ 2 * (1 - ‖z‖ ^ 2) ≤
      ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 := by
  have hnorm := norm_sum_le (Finset.range N) (fun n => c n * z ^ n)
  simp only [norm_mul, norm_pow] at hnorm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun n => ‖c n‖) (fun n => ‖z‖ ^ n)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hgap : 0 ≤ 1 - ‖z‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg z) hz 2
    rw [one_pow] at h
    exact sub_nonneg.mpr h
  calc
    _ ≤ ((∑ n ∈ Finset.range N, ‖c n‖ ^ 2) *
          ∑ n ∈ Finset.range N, (‖z‖ ^ n) ^ 2) * (1 - ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (hsq.trans hcs) hgap
    _ ≤ _ := by
      rw [mul_assoc, geometric_factor]
      exact mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (sub_le_self _ (sq_nonneg _))

/-- A point value consumes at least its normalized disk energy. -/
theorem point_energy_bound {c : ℕ → ℂ} {z w : ℂ} {E : ℝ} (hz : ‖z‖ ≤ 1)
    (hs : HasSum (fun n => ‖c n‖ ^ 2) E) (hv : HasSum (fun n => c n * z ^ n) w) :
    ‖w‖ ^ 2 * (1 - ‖z‖ ^ 2) ≤ E :=
  le_of_tendsto_of_tendsto' ((hv.tendsto_sum_nat.norm.pow 2).mul_const (1 - ‖z‖ ^ 2))
    hs.tendsto_sum_nat (finite_point_energy c hz)

theorem point_energy {c : ℕ → ℂ} {z : ℂ} {E : ℝ} (hz : ‖z‖ < 1)
    (hs : HasSum (fun n => ‖c n‖ ^ 2) E) (hv : HasSum (fun n => c n * z ^ n) 1) :
    1 - ‖z‖ ^ 2 ≤ E := by
  simpa only [norm_one, one_pow, one_mul] using point_energy_bound hz.le hs hv

private theorem squared_norm (s : ℂ) : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem disk_gap {s : ℂ} (hs : 1/2 < s.re) :
    (1 - ‖(s - 1) / s‖ ^ 2) * (s.re ^ 2 + s.im ^ 2) = 2 * s.re - 1 := by
  have hn : 0 < s.re ^ 2 + s.im ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (sq_nonneg _)
  rw [norm_div, div_pow, squared_norm s, squared_norm (s - 1), Complex.sub_re,
    Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero, sub_mul, one_mul,
    div_mul_cancel₀ _ hn.ne']
  ring

theorem disk_norm_lt_one {s : ℂ} (hs : 1/2 < s.re) :
    ‖(s - 1) / s‖ < 1 := by
  have hp : 0 < (1 - ‖(s - 1) / s‖ ^ 2) * (s.re ^ 2 + s.im ^ 2) := by
    rw [disk_gap hs]
    linarith
  have h := pos_of_mul_pos_left hp (add_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith [sq_nonneg (‖(s - 1) / s‖ - 1)]

theorem half_plane_energy {c : ℕ → ℂ} {s : ℂ} {E : ℝ} (hs : 1/2 < s.re)
    (he : HasSum (fun n => ‖c n‖ ^ 2) E)
    (hv : HasSum (fun n => c n * ((s - 1) / s) ^ n) 1) :
    2 * s.re - 1 ≤ E * (s.re ^ 2 + s.im ^ 2) := by
  rw [← disk_gap hs]
  exact mul_le_mul_of_nonneg_right (point_energy (disk_norm_lt_one hs) he hv)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))


end PrimeRadialHeatIsometry.PrincipalBridge

end
