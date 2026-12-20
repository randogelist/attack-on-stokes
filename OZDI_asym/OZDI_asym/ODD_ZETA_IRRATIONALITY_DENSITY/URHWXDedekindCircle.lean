import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# WX-02. A weighted argument principle on a closed disk

Remove one distinct zero at a time, keeping its entire multiplicity.
The only integral formulas needed are Cauchy's formula and vanishing
for a holomorphic integrand. The multiplier may vanish on the circle.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.Circle

open Filter Metric Complex
open scoped Real Topology Classical

variable {f g q : ℂ → ℂ} {c x : ℂ} {R : ℝ}

def read (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (q : ℂ → ℂ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ * ∮ z in C(c, R), logDeriv f z * q z

/-- Patch the quotient at x using the analytic unit in the local factorization. -/
private theorem remove_zero {D : Set ℂ} (hf : AnalyticOnNhd ℂ f D)
    (hx : x ∈ D) (hz : f x = 0) (hn : ¬ ∀ᶠ z in 𝓝 x, f z = 0) :
    ∃ (d : ℕ) (g : ℂ → ℂ), 0 < d ∧ AnalyticOnNhd ℂ g D ∧ g x ≠ 0 ∧
      f = fun z => (z - x) ^ d * g z := by
  obtain ⟨d, u, hu, hux, he⟩ :=
    (hf x hx).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  have hd : d ≠ 0 := by
    intro h
    have hh : f x = (x - x) ^ d • u x := he.self_of_nhds
    rw [h, pow_zero, one_smul, hz] at hh
    exact hux hh.symm
  let g := fun z => if z = x then u x else f z / (z - x) ^ d
  refine ⟨d, g, Nat.pos_of_ne_zero hd, ?_, by simpa [g] using hux, ?_⟩
  · intro y hy
    by_cases h : y = x
    · subst y
      apply hu.congr
      filter_upwards [he] with z hze
      change f z = (z - x) ^ d * u z at hze
      by_cases hzx : z = x
      · simp [g, hzx]
      · simp only [g, if_neg hzx, hze, mul_div_cancel_left₀ _ (pow_ne_zero d (sub_ne_zero.mpr hzx))]
    · have ha : AnalyticAt ℂ (fun z : ℂ => z - x) y := analyticAt_id.sub analyticAt_const
      have hp : AnalyticAt ℂ (fun z : ℂ => (z - x) ^ d) y := ha.pow d
      apply ((hf y hy).div hp (pow_ne_zero d (sub_ne_zero.mpr h))).congr
      filter_upwards [eventually_ne_nhds h] with z hzx
      change f z / (z - x) ^ d = g z
      simp only [g, if_neg hzx]
  · funext z
    by_cases h : z = x
    · simp [h, hz, zero_pow hd]
    · simp only [g, if_neg h, mul_div_cancel₀ _ (pow_ne_zero d (sub_ne_zero.mpr h))]

private theorem boundary_ne (hx : x ∈ ball c R) {z : ℂ} (hz : z ∈ sphere c R) :
    z ≠ x := by
  rintro rfl
  exact (mem_ball.mp hx).ne (mem_sphere.mp hz)

theorem read_remove (hR : 0 < R) (hx : x ∈ ball c R)
    (hg : AnalyticOnNhd ℂ g (closedBall c R)) (hng : ∀ z ∈ sphere c R, g z ≠ 0)
    (d : ℕ) (hq : DifferentiableOn ℂ q (closedBall c R)) :
    read (fun z => (z - x) ^ d * g z) c R q = (d : ℂ) * q x + read g c R q := by
  have hq' := hq.continuousOn.mono (sphere_subset_closedBall (x := c) (ε := R))
  have hi : CircleIntegrable (fun z => (d : ℂ) * ((z - x)⁻¹ * q z)) c R := by
    have hc : ContinuousOn (fun z : ℂ => (z - x)⁻¹) (sphere c R) :=
      (continuousOn_id.sub continuousOn_const).inv₀ (fun _ hz => sub_ne_zero.mpr (boundary_ne hx hz))
    exact ContinuousOn.circleIntegrable hR.le (continuousOn_const.mul (hc.mul hq'))
  have hj : CircleIntegrable (fun z => logDeriv g z * q z) c R := by
    have hc : ContinuousOn (logDeriv g) (sphere c R) :=
      (hg.deriv.continuousOn.mono sphere_subset_closedBall).div
        (hg.continuousOn.mono sphere_subset_closedBall) hng
    exact ContinuousOn.circleIntegrable hR.le (hc.mul hq')
  have he : Set.EqOn (fun z => logDeriv (fun w => (w - x) ^ d * g w) z * q z)
      (fun z => (d : ℂ) * ((z - x)⁻¹ * q z) + logDeriv g z * q z) (sphere c R) := by
    intro z hz
    change logDeriv (fun w => (w - x) ^ d * g w) z * q z =
      (d : ℂ) * ((z - x)⁻¹ * q z) + logDeriv g z * q z
    have ht : HasDerivAt (fun w : ℂ => w - x) 1 z := (hasDerivAt_id' z).sub_const x
    have hl : logDeriv (fun w => w - x) z = (z - x)⁻¹ := by
      rw [logDeriv_apply, ht.deriv, one_div]
    rw [logDeriv_mul (f := fun w => (w - x) ^ d) (g := g) z
      (pow_ne_zero d (sub_ne_zero.mpr (boundary_ne hx hz))) (hng z hz)
      (ht.differentiableAt.pow d) (hg z (sphere_subset_closedBall hz)).differentiableAt,
      logDeriv_fun_pow ht.differentiableAt, hl, add_mul, mul_assoc]
  have hC := hq.circleIntegral_sub_inv_smul hx
  simp only [smul_eq_mul] at hC
  have hn : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  unfold read
  rw [circleIntegral.integral_congr hR.le he, circleIntegral.integral_add hi hj,
    circleIntegral.integral_const_mul, hC, mul_add, mul_left_comm _ (d : ℂ),
    inv_mul_cancel_left₀ hn]

/-- The weights are positive integers independent of the multiplier.
The points in s are distinct. All lie strictly inside the circle. -/
theorem weighted_sum (hR : 0 < R) (s : Finset ℂ)
    (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hs : ∀ z ∈ closedBall c R, f z = 0 ↔ z ∈ s)
    (hi : ∀ z ∈ s, z ∈ ball c R)
    (hn : ∀ z ∈ s, ¬ ∀ᶠ w in 𝓝 z, f w = 0) :
    ∃ m : ℂ → ℕ, (∀ z ∈ s, 0 < m z) ∧ ∀ q : ℂ → ℂ,
      DifferentiableOn ℂ q (closedBall c R) →
        read f c R q = ∑ z ∈ s, (m z : ℂ) * q z := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨fun _ => 0, by simp, fun q hq => ?_⟩
    have hne : ∀ z ∈ closedBall c R, f z ≠ 0 :=
      fun z hz he => Finset.notMem_empty z ((hs z hz).mp he)
    have hlog : DifferentiableOn ℂ (logDeriv f) (closedBall c R) :=
      (hf.deriv.div hf hne).differentiableOn
    have hdiff : DiffContOnCl ℂ (fun z => logDeriv f z * q z) (ball c R) :=
      ((hlog.mul hq).mono closure_ball_subset_closedBall).diffContOnCl
    rw [read, hdiff.circleIntegral_eq_zero hR.le, mul_zero, Finset.sum_empty]
  | @insert x s hxs ih =>
    have hx := hi x (Finset.mem_insert_self x s)
    have hx' := ball_subset_closedBall hx
    obtain ⟨d, g, hd, hg, hgx, he⟩ := remove_zero hf hx'
      ((hs x hx').mpr (Finset.mem_insert_self x s)) (hn x (Finset.mem_insert_self x s))
    have hgzero : ∀ z ∈ closedBall c R, g z = 0 ↔ z ∈ s := by
      intro z hz
      by_cases hzx : z = x
      · simp [hzx, hgx, hxs]
      · simpa only [he, mul_eq_zero, Finset.mem_insert, pow_ne_zero d (sub_ne_zero.mpr hzx),
          hzx, false_or] using hs z hz
    have hi' : ∀ z ∈ s, z ∈ ball c R := fun z hz => hi z (Finset.mem_insert_of_mem hz)
    have hn' : ∀ z ∈ s, ¬ ∀ᶠ w in 𝓝 z, g w = 0 := by
      intro z hz h
      apply hn z (Finset.mem_insert_of_mem hz)
      filter_upwards [h] with w hw
      simp only [he, hw, mul_zero]
    have hb : ∀ z ∈ sphere c R, g z ≠ 0 := by
      intro z hz hz0
      have h := hi' z ((hgzero z (sphere_subset_closedBall hz)).mp hz0)
      exact boundary_ne h hz rfl
    obtain ⟨m, hm, hsum⟩ := ih hg hgzero hi' hn'
    refine ⟨fun z => if z = x then d else m z, ?_, fun q hq => ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simpa using hd
      · have hzx : z ≠ x := fun h => hxs (h ▸ hz)
        simpa only [if_neg hzx] using hm z hz
    · rw [he, read_remove hR hx hg hb d hq, hsum q hq, Finset.sum_insert hxs]
      simp only [if_pos (rfl : x = x)]
      congr 1
      refine Finset.sum_congr rfl fun z hz => ?_
      simp only [if_neg (show z ≠ x from fun h => hxs (h ▸ hz))]

#print axioms weighted_sum

end Secondgen.Admission.OddURH.WX02.Circle

end
