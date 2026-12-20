import AttackOnTPC.RHTPC.ReverseProof.Spine.MellinDifference
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The complex power on a unit interval

Two applications of the real mean-value inequality give a uniform error
for replacing the jump in the Dirichlet weight by its first derivative.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace AttackOnTPC.RHTPC

def powerError (n : ℕ) (s : ℂ) : ℂ :=
  (n:ℂ)^(-s) - ((n+1:ℕ):ℂ)^(-s) - s*(n:ℂ)^(-(s+1))

private theorem power_deriv {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (fun y : ℝ => (y:ℂ)^(-s)) (-s * (x:ℂ)^(-(s+1))) x := by
  have hn : s ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hs
    exact lt_irrefl _ hs
  rw [show -(s+1) = -s-1 by ring]
  exact hasDerivAt_ofReal_cpow_const hx.ne' (neg_ne_zero.mpr hn)

theorem powerStep_bound {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    {s : ℂ} (hs : 0 < s.re) :
    ‖(y:ℂ)^(-s) - (x:ℂ)^(-s)‖ ≤ ‖s‖ * x^(-(s.re+1)) * (y-x) := by
  have hd : ∀ t ∈ Icc x y, HasDerivWithinAt (fun u : ℝ => (u:ℂ)^(-s))
      (-s * (t:ℂ)^(-(s+1))) (Icc x y) t :=
    fun _ ht => (power_deriv (hx.trans_le ht.1) hs).hasDerivWithinAt
  have hb : ∀ t ∈ Ico x y, ‖-s * (t:ℂ)^(-(s+1))‖ ≤ ‖s‖ * x^(-(s.re+1)) := by
    intro t ht
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (hx.trans_le ht.1),
      Complex.neg_re, Complex.add_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx ht.1 (by linarith only [hs])) (norm_nonneg _)
  exact norm_image_sub_le_of_norm_deriv_le_segment'
    (f' := fun t => -s * (t:ℂ)^(-(s+1))) hd hb y ⟨hxy,le_rfl⟩

private theorem power_error_real {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ‖(x:ℂ)^(-s) - ((x+1:ℝ):ℂ)^(-s) - s*(x:ℂ)^(-(s+1))‖ ≤
      ‖s‖ * ‖s+1‖ * x^(-(s.re+2)) := by
  let g : ℝ → ℂ := fun t => (t:ℂ)^(-(s+1))
  let F : ℝ → ℂ := fun t => (t:ℂ)^(-s) + (t:ℂ) * (s * g x)
  let d : ℝ → ℂ := fun t => -s * (g t - g x)
  have hd : ∀ t ∈ Icc x (x+1), HasDerivWithinAt F (d t) (Icc x (x+1)) t := by
    intro t ht
    have hc : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 t := by
      simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
    have he : d t = -s * (t:ℂ)^(-(s+1)) + 1 * (s * g x) := by
      change -s * ((t:ℂ)^(-(s+1)) - g x) = _
      ring
    rw [he]
    exact ((power_deriv (hx.trans_le ht.1) hs).add
      (hc.mul_const (s * g x))).hasDerivWithinAt
  have hb : ∀ t ∈ Ico x (x+1), ‖d t‖ ≤ ‖s‖ * ‖s+1‖ * x^(-(s.re+2)) := by
    intro t ht
    have hs' : 0 < (s+1).re := by
      rw [Complex.add_re, Complex.one_re]
      linarith only [hs]
    have h := powerStep_bound hx ht.1 hs'
    rw [Complex.add_re, Complex.one_re, show s.re+1+1 = s.re+2 by ring] at h
    unfold d g
    rw [norm_mul, norm_neg, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h.trans ?_) (norm_nonneg _)
    exact mul_le_of_le_one_right (by positivity) (by linarith only [ht.2])
  have hi : x+1 ∈ Icc x (x+1) := ⟨by linarith,le_rfl⟩
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f' := d) hd hb (x+1) hi
  rw [show x+1-x=1 by ring, mul_one, norm_sub_rev] at h
  have he : F x - F (x+1) =
      (x:ℂ)^(-s) - ((x+1:ℝ):ℂ)^(-s) - s*(x:ℂ)^(-(s+1)) := by
    unfold F g
    rw [Complex.ofReal_add, Complex.ofReal_one]
    ring
  rwa [he] at h

theorem powerError_bound {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    ‖powerError n s‖ ≤ ‖s‖ * ‖s+1‖ * (n:ℝ)^(-(s.re+2)) := by
  have hx : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  simpa only [powerError, Nat.cast_add, Nat.cast_one, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one] using power_error_real hx hs

theorem powerError_analytic {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    AnalyticAt ℂ (powerError n) s := by
  have hn0 : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hn1 : ((n+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hneg : Differentiable ℂ (fun z : ℂ => -z) := by fun_prop
  have hneg' : Differentiable ℂ (fun z : ℂ => -(z+1)) := by fun_prop
  have hi : Differentiable ℂ (fun z : ℂ => z) := differentiable_id
  have hd : Differentiable ℂ (powerError n) :=
    ((hneg.const_cpow (Or.inl hn0)).sub (hneg.const_cpow (Or.inl hn1))).sub
      (hi.mul (hneg'.const_cpow (Or.inl hn0)))
  exact hd.analyticAt s

end AttackOnTPC.RHTPC
