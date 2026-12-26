import EmporerAllDimensions.Spine.SchwartzSplit
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring

/-!
A compactly supported smooth window for local Fourier analysis. Normalizing a
radial bump by its positive periodization gives an exact partition of unity
over the entire integer lattice. The sum is locally finite, including at the
boundaries of the individual supports.
-/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.SchwartzWindows

open AttackOnStokes.Bridges.DomainFrechetIsomorphism SchwartzSplit Filter
open scoped BigOperators Topology ContDiff

variable {d : ℕ}

def shift (k : Fin d → ℤ) : V d := WithLp.toLp 2 (fun i => (k i : ℝ))

theorem shift_add (k l : Fin d → ℤ) : shift (k+l) = shift k + shift l := by
  apply PiLp.ext
  intro i
  exact Int.cast_add (k i) (l i)

private def cutoff (d : ℕ) : ContDiffBump (0 : V d) :=
  ⟨(d : ℝ) + 1, (d : ℝ) + 2, by positivity, by linarith⟩

private theorem outside {x : V d} (h : (d : ℝ) + 2 ≤ ‖x‖) : cutoff d x = 0 := by
  apply (cutoff d).zero_of_le_dist
  rw [dist_zero_right]
  exact h

private theorem cover (x : V d) : ∃ k : Fin d → ℤ, cutoff d (x - shift k) = 1 := by
  let k := fun i : Fin d => ⌊x i⌋
  have hi (i : Fin d) : ((x - shift k) i)^2 ≤ (1 : ℝ) := by
    change (x i - (⌊x i⌋ : ℝ)) ^ 2 ≤ 1
    have h₀ : 0 ≤ x i - (⌊x i⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le _)
    have h₁ : x i - (⌊x i⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one (x i)]
    nlinarith
  have hnorm : ‖x - shift k‖ ^ 2 ≤ (d : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)).trans_eq (by simp)
  refine ⟨k, (cutoff d).one_of_mem_closedBall ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖x - shift k‖ ≤ (d : ℝ) + 1
  linarith [sq_nonneg (‖x - shift k‖ - 1), norm_nonneg (x - shift k)]

/-- A fixed finite set contains every active translate for the whole unit
neighborhood of x. -/
private theorem local_support (x : V d) :
    ∃ s : Finset (Fin d → ℤ), ∀ y : V d, dist y x < 1 →
      ∀ k ∉ s, cutoff d (y - shift k) = 0 := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (‖x‖ + 1 + ((d : ℝ) + 2))
  refine ⟨Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)), ?_⟩
  intro y hy k hk
  apply outside
  by_contra! h
  have hy' : ‖y‖ ≤ dist y x + ‖x‖ := by
    simpa only [dist_zero_right] using dist_triangle y x 0
  have hk' : ‖shift k‖ ≤ ‖y - shift k‖ + ‖y‖ := by
    have ht := dist_triangle (shift k) y 0
    rw [dist_zero_right, dist_zero_right, dist_comm (shift k), dist_eq_norm] at ht
    exact ht
  have hsmall : ‖shift k‖ < (N : ℝ) := by linarith
  apply hk
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have hh : ‖(k i : ℝ)‖ ≤ ‖shift k‖ := PiLp.norm_apply_le (shift k) i
  rw [Real.norm_eq_abs] at hh
  obtain ⟨hl, hu⟩ := abs_le.mp (hh.trans hsmall.le)
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

def periodization (x : V d) : ℝ := ∑' k : Fin d → ℤ, cutoff d (x - shift k)

private theorem period_sum (x : V d) :
    HasSum (fun k : Fin d → ℤ => cutoff d (x - shift k)) (periodization x) := by
  obtain ⟨s, hs⟩ := local_support x
  exact (summable_of_ne_finset_zero (s := s)
    (f := fun k : Fin d → ℤ => cutoff d (x - shift k)) (hs x (by simp))).hasSum

theorem periodization_ge_one (x : V d) : 1 ≤ periodization x := by
  obtain ⟨k, hk⟩ := cover x
  rw [← hk]
  exact (period_sum x).summable.le_tsum k (fun _ _ => (cutoff d).nonneg)

theorem periodization_shift (x : V d) (k : Fin d → ℤ) :
    periodization (x - shift k) = periodization x := by
  have he := (Equiv.addLeft k).tsum_eq (fun l : Fin d → ℤ => cutoff d (x - shift l))
  refine Eq.trans ?_ he
  apply tsum_congr
  intro l
  change cutoff d (x - shift k - shift l) = cutoff d (x - shift (k+l))
  rw [shift_add, sub_sub]

theorem periodization_smooth (d : ℕ) : ContDiff ℝ ∞ (@periodization d) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨s, hs⟩ := local_support x
  have ht : ContDiff ℝ ∞ (fun y : V d => ∑ k ∈ s, cutoff d (y - shift k)) := by
    apply ContDiff.sum (f := fun (k : Fin d → ℤ) (y : V d) => cutoff d (y - shift k))
    intro k _
    exact (cutoff d).contDiff.comp (contDiff_id.sub contDiff_const)
  apply ht.contDiffAt.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds x (show (0 : ℝ) < 1 by norm_num)] with y hy
  exact tsum_eq_sum (hs y (Metric.mem_ball.mp hy))

private def normalized (d : ℕ) (x : V d) : ℝ := cutoff d x * (periodization x)⁻¹

private theorem compact_normalized (d : ℕ) : HasCompactSupport (normalized d) :=
  (cutoff d).hasCompactSupport.mul_right (f' := fun x => (periodization x)⁻¹)

def window (d : ℕ) : Scalar d :=
  (compact_normalized d).toSchwartzMap
    ((cutoff d).contDiff.mul ((periodization_smooth d).inv
      (fun x => (zero_lt_one.trans_le (periodization_ge_one x)).ne')))

theorem window_compact (d : ℕ) : HasCompactSupport (window d) := compact_normalized d

theorem window_vanishes {x : V d} (h : (d : ℝ) + 2 ≤ ‖x‖) : window d x = 0 := by
  change cutoff d x * (periodization x)⁻¹ = 0
  rw [outside h, zero_mul]

theorem window_nonneg (x : V d) : 0 ≤ window d x :=
  mul_nonneg (cutoff d).nonneg (inv_nonneg.mpr (zero_le_one.trans (periodization_ge_one x)))

theorem partition (x : V d) :
    HasSum (fun k : Fin d → ℤ => window d (x - shift k)) 1 := by
  have h := (period_sum x).mul_right (periodization x)⁻¹
  rw [mul_inv_cancel₀ (zero_lt_one.trans_le (periodization_ge_one x)).ne'] at h
  apply h.congr_fun
  intro k
  change cutoff d (x - shift k) * (periodization (x - shift k))⁻¹ = _
  rw [periodization_shift]

theorem reconstruct (f : V d → ℝ) (x : V d) :
    HasSum (fun k : Fin d → ℤ => window d (x - shift k) * f x) (f x) := by
  simpa only [one_mul] using (partition x).mul_right (f x)

/-- Every piece is returned to the same fixed ball before taking Fourier coefficients. -/
def piece (k : Fin d → ℤ) : Scalar d →L[ℝ] Scalar d :=
  (SchwartzMap.smulLeftCLM ℝ (window d)).comp (SchwartzMap.compSubConstCLM ℝ (-(shift k)))

theorem piece_apply (k : Fin d → ℤ) (f : Scalar d) (x : V d) :
    piece k f x = window d x * f (x + shift k) := by
  rw [piece, ContinuousLinearMap.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply (window d).hasTemperateGrowth,
    SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, smul_eq_mul]

theorem piece_vanishes (k : Fin d → ℤ) (f : Scalar d) {x : V d}
    (h : (d : ℝ) + 2 ≤ ‖x‖) : piece k f x = 0 := by
  rw [piece_apply, window_vanishes h, zero_mul]

theorem piece_reconstruct (f : Scalar d) (x : V d) :
    HasSum (fun k : Fin d → ℤ => piece k f (x - shift k)) (f x) := by
  apply (reconstruct f x).congr_fun
  intro k
  rw [piece_apply, sub_add_cancel]

def analysis (d : ℕ) : Scalar d →L[ℝ] ((Fin d → ℤ) → Scalar d) :=
  ContinuousLinearMap.pi piece

theorem analysis_injective (d : ℕ) : Function.Injective (analysis d) := by
  intro f g h
  apply SchwartzMap.ext
  intro x
  apply (piece_reconstruct f x).unique
  apply (piece_reconstruct g x).congr_fun
  intro k
  exact congrArg (fun u : Scalar d => u (x - shift k)) (congrFun h k)

end EmporerAllDimensions.SchwartzWindows
end
