import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Factor
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz

/-!
# WX-05. Oscillation of a logarithmic derivative on an inner disk

Normalize a primitive of g'/g at zero. Borel–Carathéodory bounds that
primitive, Cauchy bounds its derivative, and Schwarz bounds the change
of the derivative from the center. Only an upper modulus bound is used.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter Metric
open scoped Topology

namespace LogDisk

theorem log_primitive {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hg : Differentiable ℂ g)
    (hn : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ DifferentiableOn ℂ F (ball 0 R) ∧
      (∀ z ∈ ball (0 : ℂ) R, deriv F z = logDeriv g z) ∧
      ∀ z ∈ ball (0 : ℂ) R, g z = g 0 * Complex.exp (F z) := by
  have hd : DifferentiableOn ℂ (logDeriv g) (ball 0 R) := by
    intro z hz
    exact ((hg.analyticAt z).deriv.differentiableAt.div (hg z) (hn z hz)).differentiableWithinAt
  obtain ⟨F, hF0, hF⟩ := hd.isExactOn_ball.with_val_at 0 0
  have hf : DifferentiableOn ℂ F (ball 0 R) :=
    fun z hz => (hF z hz).differentiableAt.differentiableWithinAt
  let e (z : ℂ) := Complex.exp (F z)
  have he : DifferentiableOn ℂ e (ball 0 R) :=
    fun z hz => (hF z hz).cexp.differentiableAt.differentiableWithinAt
  have heq : Set.EqOn (logDeriv g) (logDeriv e) (ball 0 R) := by
    intro z hz
    change logDeriv g z = deriv (fun w => Complex.exp (F w)) z / Complex.exp (F z)
    rw [(hF z hz).cexp.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  obtain ⟨c, _, hc⟩ := (logDeriv_eqOn_iff hg.differentiableOn he isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected (fun _ _ => Complex.exp_ne_zero _) hn).mp heq
  have hc0 : g 0 = c := by
    simpa only [Pi.smul_apply, smul_eq_mul, e, hF0, Complex.exp_zero, mul_one] using
      hc (mem_ball_self hR)
  refine ⟨F, hF0, hf, fun z hz => (hF z hz).deriv, fun z hz => ?_⟩
  rw [hc0]
  exact hc hz

theorem derivative_bound {F : ℂ → ℂ} {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hf : DifferentiableOn ℂ F (ball 0 (3*r))) (h0 : F 0 = 0)
    (h : ∀ z ∈ ball (0 : ℂ) (3*r), (F z).re ≤ M)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) : ‖deriv F z‖ ≤ 4 * M / r := by
  have hsub : closedBall z r ⊆ ball (0 : ℂ) (3*r) :=
    closedBall_subset_ball' (by linarith [mem_ball.mp hz])
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hf.diffContOnCl_ball hsub) ?_
  intro w hw
  have hw' := hsub (sphere_subset_closedBall hw)
  have hb : ‖w‖ ≤ 2*r := by
    rw [← dist_zero_right]
    linarith [dist_triangle w z 0, mem_sphere.mp hw, mem_ball.mp hz]
  have hu : Set.MapsTo F (ball 0 (3*r)) {v | v.re ≤ M} := fun _ hv => h _ hv
  refine (Complex.borelCaratheodory_zero hM hf hu (by positivity) hw' h0).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 3*r - ‖w‖)]
  nlinarith [mul_le_mul_of_nonneg_left hb hM.le]

theorem oscillation {g : ℂ → ℂ} {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hg : Differentiable ℂ g) (hn : ∀ z ∈ ball (0 : ℂ) (3*r), g z ≠ 0)
    (hb : ∀ z ∈ ball (0 : ℂ) (3*r), ‖g z‖ ≤ ‖g 0‖ * Real.exp M)
    {w : ℂ} (hw : ‖w‖ < r) :
    ‖logDeriv g w - logDeriv g 0‖ ≤ 8 * (M / r^2) * ‖w‖ := by
  have hR : 0 < 3*r := by positivity
  obtain ⟨F, h0, hf, hd, he⟩ := log_primitive hR hg hn
  have hp := norm_pos_iff.mpr (hn 0 (mem_ball_self hR))
  have hre : ∀ z ∈ ball (0 : ℂ) (3*r), (F z).re ≤ M := by
    intro z hz
    have hu := hb z hz
    rw [he z hz, norm_mul, Complex.norm_exp] at hu
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_left hu hp)
  have hsmall : ball (0 : ℂ) r ⊆ ball 0 (3*r) := ball_subset_ball (by linarith)
  have hs : Set.MapsTo (deriv F) (ball 0 r) (closedBall (deriv F 0) (8*M/r)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    have h₁ := derivative_bound hr hM hf h0 hre hz
    have h₂ := derivative_bound hr hM hf h0 hre (mem_ball_self hr)
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have hw' : w ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr hw
  have ht := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    ((hf.deriv isOpen_ball).mono hsmall) hs hw'
  rw [hd w (hsmall hw'), hd 0 (mem_ball_self hR), dist_zero_right, dist_eq_norm] at ht
  exact ht.trans_eq (by field_simp <;> ring)

end LogDisk

end Secondgen.Admission.OddURH.WX05

end
