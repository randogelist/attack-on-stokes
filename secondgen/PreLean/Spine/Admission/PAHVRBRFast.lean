import PreLean.Spine.Admission.PAHVRBRFastTail
import PreLean.Spine.Admission.PAHVRBRSingle

/-!
# An accelerated finite binomial reading

Keep the binomial exponent N and the finite jet input at stage N. Extend
the arithmetic sum to the same 4^N terms used to approximate each jet.
The resulting absolute error is little-o of 2^(-N).
-/

noncomputable section

namespace Secondgen.Admission

open Filter MvPolynomial
open scoped Topology

/-- Each row is a finite sum for a single coordinate with derivative one. -/
def brFast (p : Poly) (N : ℕ) : ℂ :=
  ∑ i ∈ p.vars, aeval (ahvrExplicitInput N) (pderiv i p) *
    brPrefix (X i) (4 ^ N) N

theorem brPrefix_eq_rows (p : Poly) (M N : ℕ) :
    brPrefix p M N = ∑ i ∈ p.vars, gradient p i * brPrefix (X i) M N := by
  simp only [brPrefix, vars_X, mangoldtBeta, beta, Finset.sum_singleton,
    gradient, pderiv_X_self, map_one, one_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
  ac_rfl

theorem brFast_error (p : Poly) :
    Tendsto (fun N => (2 : ℂ) ^ N * (brFast p N - brExact p N)) atTop (𝓝 0) := by
  have h : Tendsto (fun N => (2 : ℂ) ^ N * (brFast p N - brPrefix p (4 ^ N) N))
      atTop (𝓝 (∑ _i ∈ p.vars, (0 : ℂ))) := by
    simp only [brFast, brPrefix_eq_rows p, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine tendsto_finsetSum p.vars ?_
    intro i _
    have ht := (brFourEval (pderiv i p)).mul (brFastPrefix_limit (X i))
    rw [zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards with N
    have hpow : (4 : ℂ) ^ N = (2 : ℂ) ^ N * 2 ^ N := by rw [← mul_pow]; norm_num
    rw [hpow, gradient, ← sub_mul]
    have hn : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    rw [mul_assoc, mul_assoc, mul_left_comm ((2 : ℂ) ^ N) _ (_ / _), mul_div_cancel₀ _ hn]
  rw [Finset.sum_const_zero] at h
  have ht := h.sub (brFastTail_limit p)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards with N
  ring

theorem brFast_eventual_bound (p : Poly) :
    ∀ᶠ N in atTop, ‖brFast p N - brExact p N‖ ≤ (1 / 2 : ℝ) ^ N := by
  filter_upwards [(brFast_error p).norm.eventually (gt_mem_nhds
    (by norm_num : ‖(0 : ℂ)‖ < 1))] with N hN
  change ‖(2 : ℂ) ^ N * (brFast p N - brExact p N)‖ < 1 at hN
  rw [norm_mul, norm_pow, Complex.norm_two, mul_comm] at hN
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
  exact hN.le

end Secondgen.Admission
