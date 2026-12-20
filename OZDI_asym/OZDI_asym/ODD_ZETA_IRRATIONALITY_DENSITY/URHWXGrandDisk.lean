import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finding a polynomial zero near an isolated zero

The maximum modulus principle applied to the reciprocal forces a zero
inside the disk. Uniform convergence on closed annuli then forces every
choice of such zeros to converge to the center.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter Metric
open scoped Topology

namespace Disk

variable {P : ℕ → Polynomial ℂ} {f : ℂ → ℂ} {z : ℂ} {r : ℝ}

theorem bound (hr : 0 < r) (hd : DifferentiableOn ℂ f (closedBall z r))
    {B : ℝ} (hb : ∀ w ∈ sphere z r, ‖f w‖ ≤ B) :
    ∀ w ∈ closedBall z r, ‖f w‖ ≤ B := by
  intro w hw
  rw [← closure_ball z hr.ne'] at hw
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hd.diffContOnCl_ball (Set.Subset.refl _))
    (fun u hu => hb u (frontier_ball_subset_sphere hu)) hw

theorem uniform_of_sphere (hr : 0 < r) (hd : DifferentiableOn ℂ f (closedBall z r))
    (hu : TendstoUniformlyOn (fun n w => (P n).eval w) f atTop (sphere z r)) :
    TendstoUniformlyOn (fun n w => (P n).eval w) f atTop (closedBall z r) := by
  refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε/2) (half_pos hε)] with n hn
  have hsub : DifferentiableOn ℂ (fun w => f w - (P n).eval w) (closedBall z r) :=
    hd.sub (P n).differentiable.differentiableOn
  intro w hw
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (bound hr hsub ?_ w hw) (half_lt_self hε)
  intro u hu'
  simpa only [dist_eq_norm] using (hn u hu').le

theorem nonvanishing {K : Set ℂ} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hne : ∀ w ∈ K, f w ≠ 0)
    (hu : TendstoUniformlyOn (fun n w => (P n).eval w) f atTop K) :
    ∀ᶠ n in atTop, ∀ w ∈ K, (P n).eval w ≠ 0 := by
  obtain ⟨c, hc, hlow⟩ := hK.exists_forall_le' hf.norm
    (fun w hw => norm_pos_iff.mpr (hne w hw))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu c hc] with n hn
  intro w hw hzero
  have h : dist (f w) ((P n).eval w) < c := hn w hw
  rw [hzero, dist_zero_right] at h
  exact h.not_ge (hlow w hw)

theorem exists_root (hr : 0 < r) {p : Polynomial ℂ} {c : ℝ} (hc : 0 < c)
    (hz : ‖p.eval z‖ < c) (hb : ∀ w ∈ sphere z r, c ≤ ‖p.eval w‖) :
    ∃ a ∈ closedBall z r, p.eval a = 0 := by
  by_contra! hne
  have hi : DifferentiableOn ℂ (fun w => (p.eval w)⁻¹) (closedBall z r) :=
    p.differentiable.differentiableOn.inv hne
  have hcenter := mem_closedBall_self (x := z) hr.le
  have h := bound hr hi (B := 1/c) (fun w hw => by
    rw [norm_inv, ← one_div]
    exact one_div_le_one_div_of_le hc (hb w hw)) z hcenter
  rw [norm_inv, ← one_div] at h
  exact (one_div_lt_one_div_of_lt (norm_pos_iff.mpr (hne z hcenter)) hz).not_ge h

/-- This choice need only be a root for sufficiently large indices. -/
theorem branch (hr : 0 < r) (hf : ContinuousOn f (closedBall z r)) (hz : f z = 0)
    (hne : ∀ w ∈ closedBall z r, w ≠ z → f w ≠ 0)
    (hu : TendstoUniformlyOn (fun n w => (P n).eval w) f atTop (closedBall z r)) :
    ∃ a : ℕ → ℂ, Tendsto a atTop (𝓝 z) ∧
      ∀ᶠ n in atTop, a n ∈ closedBall z r ∧ (P n).eval (a n) = 0 := by
  obtain ⟨c, hc, hlow⟩ := (isCompact_sphere z r).exists_forall_le'
    (hf.mono sphere_subset_closedBall).norm (fun w hw =>
      norm_pos_iff.mpr (hne w (sphere_subset_closedBall hw) (ne_of_mem_sphere hw hr.ne')))
  let a := fun n => Classical.epsilon (fun w => w ∈ closedBall z r ∧ (P n).eval w = 0)
  have ha : ∀ᶠ n in atTop, a n ∈ closedBall z r ∧ (P n).eval (a n) = 0 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (c/2) (half_pos hc)] with n hn
    apply Classical.epsilon_spec (p := fun w => w ∈ closedBall z r ∧ (P n).eval w = 0)
    refine exists_root hr (half_pos hc) ?_ ?_
    · simpa only [hz, dist_zero_left] using hn z (mem_closedBall_self hr.le)
    · intro w hw
      have hb := hn w (sphere_subset_closedBall hw)
      rw [dist_eq_norm] at hb
      have he := (norm_sub_norm_le (f w) ((P n).eval w)).trans_lt hb
      linarith [hlow w hw]
  refine ⟨a, Metric.tendsto_nhds.mpr ?_, ha⟩
  intro δ hδ
  let K := closedBall z r ∩ (ball z δ)ᶜ
  have hK : IsCompact K := (isCompact_closedBall z r).inter_right isOpen_ball.isClosed_compl
  have hsub : K ⊆ closedBall z r := Set.inter_subset_left
  have hn := nonvanishing hK (hf.mono hsub)
    (fun w hw => hne w hw.1 (fun e => hw.2 (by rw [e]; exact mem_ball_self hδ)))
    (hu.mono hsub)
  filter_upwards [ha, hn] with n han hnn
  change a n ∈ ball z δ
  by_contra he
  exact hnn (a n) ⟨han.1, he⟩ han.2

end Disk

end Secondgen.Admission.OddURH.GrandReadout

end
