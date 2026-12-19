import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHMoments
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHNewton
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-!
# Recover a reciprocal Dirichlet series from differences of odd samples

On the real interval 0 < x < 1 absolute convergence of the original
Dirichlet series justifies the double sum. This identifies the analytic
germ on an interval, without appealing to uniqueness at infinity.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

private theorem node_nonneg (n : ℕ) : 0 ≤ node n := by
  have h : (1:ℝ) ≤ ((n:ℝ)+1)^2 := one_le_pow₀ (by simp)
  exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one h |>.trans (by norm_num))

private theorem scalar_sum (x : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ => Ring.choose (x + k - 1) k * node n ^ k)
      (((n:ℝ)+1) ^ (2*x : ℝ)) := by
  have h : node n ∈ Metric.eball (0:ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.enorm_eq_ofReal (node_nonneg n),
      ENNReal.ofReal_lt_one]
    exact sub_lt_self _ (by positivity)
  have he : 1 / (1 - node n) ^ x = ((n:ℝ)+1) ^ (2*x : ℝ) := by
    rw [node, sub_sub_cancel, one_div, one_div, Real.inv_rpow (by positivity),
      inv_inv, Real.rpow_mul (by positivity), Real.rpow_ofNat]
  have hs := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero x).hasSum_sub h
  simpa only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, he] using hs

private theorem weighted_term (g : ℕ → ℂ) (x : ℝ) (n : ℕ) :
    LSeries.term g (3 - 2*(x:ℂ)) (n+1) =
      atom g n * Complex.ofReal (((n:ℝ)+1) ^ (2*x : ℝ)) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), Nat.cast_succ, atom, Complex.ofReal_cpow (by positivity)]
  push_cast
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  rw [Complex.cpow_sub _ _ hn, Complex.cpow_ofNat, div_div_eq_mul_div, div_mul_eq_mul_div]

private def entry (g : ℕ → ℂ) (x : ℝ) (p : ℕ × ℕ) : ℂ :=
  basis (x:ℂ) p.2 * (atom g p.1 * (node p.1 : ℂ)^p.2)

private theorem row_sum (g : ℕ → ℂ) (x : ℝ) (n : ℕ) :
    HasSum (fun k => entry g x (n,k)) (LSeries.term g (3 - 2*(x:ℂ)) (n+1)) := by
  rw [weighted_term]
  refine ((Complex.hasSum_ofReal.mpr (scalar_sum x n)).mul_left (atom g n)).congr_fun ?_
  intro k
  simp only [entry, basis_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

private theorem norm_row_sum (g : ℕ → ℂ) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    HasSum (fun k => ‖entry g x (n,k)‖) ‖LSeries.term g (3 - 2*(x:ℂ)) (n+1)‖ := by
  rw [weighted_term, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  refine ((scalar_sum x n).mul_left ‖atom g n‖).congr_fun ?_
  intro k
  simp only [entry, norm_mul, norm_pow, basis_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (basis_pos hx k), abs_of_nonneg (node_nonneg n)]
  ring

set_option maxHeartbeats 800000 in
/-- All input values are on the odd lattice except the value being recovered. -/
theorem interpolate {g f : ℕ → ℂ} {x : ℝ} {a : ℂ} (hx : 0 < x)
    (h : ∀ j : ℕ, LSeriesHasSum g (3+2*(j:ℂ)) (f j))
    (ha : LSeriesHasSum g (3-2*(x:ℂ)) a) :
    HasSum (fun k => basis (x:ℂ) k * delta f k) a := by
  unfold LSeriesHasSum at ha
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, LSeries.term_zero, sub_zero] at ha
  have ht : Summable (entry g x) := by
    apply summable_norm_iff.mp
    refine (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖entry g x p‖) (fun _ => norm_nonneg _)).mpr
      ⟨fun n => (norm_row_sum g hx n).summable, ?_⟩
    exact (ha.summable.norm.hasSum.congr_fun fun n => (norm_row_sum g hx n).tsum_eq).summable
  have he : (∑' p, entry g x p) = a :=
    (ht.hasSum.prod_fiberwise (g := fun n => LSeries.term g (3-2*(x:ℂ)) (n+1)) (row_sum g x)).unique ha
  have hall : HasSum (entry g x) a := he ▸ ht.hasSum
  have hs : HasSum (fun p : ℕ × ℕ => entry g x p.swap) a :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hall
  exact hs.prod_fiberwise fun k => (delta_moment h k).mul_left (basis (x:ℂ) k)

/-- A strictly real test on finite differences of the supplied samples. -/
def Control (f : ℕ → ℂ) (a : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x < a → Summable (fun k => ‖basis (x:ℂ) k * delta f k‖)

def samples (F : ℂ → ℂ) (j : ℕ) : ℂ := (F (3+2*(j:ℂ)))⁻¹

def HasInverseSeries (F : ℂ → ℂ) : Prop :=
  ∃ g : ℕ → ℂ, ∀ s : ℂ, 1 < s.re → LSeriesHasSum g s (F s)⁻¹

theorem inverse_interpolate {F : ℂ → ℂ} (hf : HasInverseSeries F)
    {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    HasSum (fun k => basis (x:ℂ) k * delta (samples F) k) (F (3-2*(x:ℂ)))⁻¹ := by
  obtain ⟨g, hg⟩ := hf
  refine interpolate (g := g) hx (fun j => hg _ ?_) (hg _ ?_)
  · simp
    <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  · simp
    <;> linarith

theorem control_one {F : ℂ → ℂ} (hf : HasInverseSeries F) :
    Control (samples F) 1 :=
  fun _ hx hx' => (inverse_interpolate hf hx hx').summable.norm

#print axioms interpolate
#print axioms inverse_interpolate
#print axioms control_one

end Secondgen.Admission.OddURH

end
