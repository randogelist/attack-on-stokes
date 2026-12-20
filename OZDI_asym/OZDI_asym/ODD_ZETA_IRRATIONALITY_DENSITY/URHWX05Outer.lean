import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05DiskSum
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05LogDisk
import Mathlib.Analysis.Complex.AbsMax

/-!
# WX-05. A bound on the outer circle controls the entire quotient

Every removed root is closer to the anchor than to any point on the
outer circle. Comparing the products before taking logarithms avoids
any lower bound on root separation or estimates of the zero count.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter Metric TheEndOfRH
open scoped Topology

theorem shifted_logDeriv {g : ℂ → ℂ} (hg : Differentiable ℂ g) (a w : ℂ) :
    logDeriv (fun z => g (a + z)) w = logDeriv g (a + w) := by
  have hd := (hasDerivAt_id' w).const_add a
  change logDeriv (g ∘ (fun z => a + z)) w = _
  rw [logDeriv_comp (hg _) hd.differentiableAt, hd.deriv, mul_one]

theorem normalized_bound {A B D M : ℝ} (hA : 0 < A) (hD : 0 ≤ D)
    (h : A * B ≤ D * Real.exp M) :
    B ≤ D * Real.exp (M + (1 + |Real.log A|)) := by
  apply le_of_mul_le_mul_left _ hA
  refine h.trans ?_
  rw [mul_left_comm A D]
  apply mul_le_mul_of_nonneg_left _ hD
  calc
    Real.exp M ≤ Real.exp (Real.log A + (M + (1 + |Real.log A|))) :=
      Real.exp_le_exp.mpr (by linarith [neg_le_abs (Real.log A)])
    _ = _ := by rw [Real.exp_add, Real.exp_log hA]

namespace Completion

variable {H : StripLFamily} {m : H.Object} (C : Completion H m)

theorem product_compare {a z : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : dist a ((1 : ℂ)/2) < r) (hz : z ∈ sphere ((1 : ℂ)/2) (16*r)) :
    ‖rootProduct (C.disk (4*r)) a‖ ≤ ‖rootProduct (C.disk (4*r)) z‖ := by
  simp only [rootProduct, Complex.norm_prod]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
  intro s hs
  rw [norm_pow, norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← dist_eq_norm, ← dist_eq_norm]
  have hw := (C.mem_disk _ _).mp hs
  have h₁ := dist_triangle a ((1 : ℂ)/2) s.val
  rw [dist_comm ((1 : ℂ)/2) s.val] at h₁
  linarith [mem_sphere.mp hz, dist_triangle z s.val ((1 : ℂ)/2)]

theorem quotient_bound {g : ℂ → ℂ} {a : ℂ} {r M : ℝ}
    (hr : 0 < r) (ha : dist a ((1 : ℂ)/2) < r) (hne : C.J a ≠ 0)
    (hg : Differentiable ℂ g)
    (he : ∀ z, C.J z = rootProduct (C.disk (4*r)) z * g z)
    (hb : ∀ z ∈ sphere ((1 : ℂ)/2) (16*r), ‖C.J z‖ ≤ Real.exp M)
    {w : ℂ} (hw : dist w ((1 : ℂ)/2) ≤ 4*r) :
    ‖g w‖ ≤ ‖g a‖ * Real.exp (M + (1 + |Real.log ‖C.J a‖|)) := by
  have hi : w ∈ ball ((1 : ℂ)/2) (16*r) := mem_ball.mpr (by linarith)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg.diffContOnCl
    ?_ (subset_closure hi)
  intro z hz
  have hs : z ∈ sphere ((1 : ℂ)/2) (16*r) := frontier_ball_subset_sphere hz
  apply normalized_bound (norm_pos_iff.mpr hne) (norm_nonneg _)
  calc
    ‖C.J a‖ * ‖g z‖ = ‖rootProduct (C.disk (4*r)) a‖ * ‖g a‖ * ‖g z‖ := by
      rw [he a, norm_mul]
    _ ≤ ‖rootProduct (C.disk (4*r)) z‖ * ‖g a‖ * ‖g z‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (C.product_compare hr ha hs) (norm_nonneg _)) (norm_nonneg _)
    _ = ‖g a‖ * ‖C.J z‖ := by rw [he z, norm_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb z hs) (norm_nonneg _)

theorem remainder_change {a b : ℂ} {r M : ℝ} (hr : 0 < r) (hm : 0 ≤ M)
    (ha : dist a ((1 : ℂ)/2) < r) (hw : ‖b - a‖ < r)
    (hna : C.J a ≠ 0) (hnb : C.J b ≠ 0)
    (hb : ∀ z ∈ sphere ((1 : ℂ)/2) (16*r), ‖C.J z‖ ≤ Real.exp M) :
    ‖C.remainder (4*r) b - C.remainder (4*r) a‖ ≤
      8 * ((M + (1 + |Real.log ‖C.J a‖|)) / r^2) * ‖b - a‖ := by
  obtain ⟨g, hg, he, hn⟩ := C.extract_disk (4*r)
  let f (z : ℂ) := g (a + z)
  have hf : Differentiable ℂ f :=
    hg.comp (show Differentiable ℂ (fun z => a + z) by fun_prop)
  have hdist (z : ℂ) (hz : z ∈ ball (0 : ℂ) (3*r)) :
      dist (a + z) ((1 : ℂ)/2) ≤ 4*r := by
    have hh := dist_triangle (a+z) a ((1 : ℂ)/2)
    rw [dist_eq_norm (a+z) a, add_sub_cancel_left] at hh
    linarith [mem_ball_zero_iff.mp hz]
  have hpos : 0 < M + (1 + |Real.log ‖C.J a‖|) := by positivity
  have h := LogDisk.oscillation hr hpos hf (fun z hz => hn _ (hdist z hz))
    (fun z hz => by
      change ‖g (a + z)‖ ≤ ‖g (a + 0)‖ * _
      rw [add_zero]
      exact C.quotient_bound hr ha hna hg he hb (hdist z hz)) hw
  unfold f at h
  rw [shifted_logDeriv hg, shifted_logDeriv hg, add_sub_cancel, add_zero] at h
  rw [C.remainder_eq hg he hnb, C.remainder_eq hg he hna]
  exact h

end Completion

end Secondgen.Admission.OddURH.WX05

end
