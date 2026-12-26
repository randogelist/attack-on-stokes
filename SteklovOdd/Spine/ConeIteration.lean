import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Linarith

/-! Comparison by iteration on a cone. Only invariance of the cone and
positivity and contraction of one linear functional are needed. -/

namespace SteklovOdd

theorem cone_iteration_le_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : E → Prop} {B : E →ₗ[ℝ] E} {J : E →ₗ[ℝ] ℝ}
    {u v : E} {c r : ℝ} (hB : ∀ w, P w → P (B w)) (hJ : ∀ w, P w → 0 ≤ J w)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hdec : ∀ w, P w → J (B w) ≤ r * J w)
    (hu : P u) (hv : P v) (hc : 0 ≤ c)
    (hd : P ((v - c • u) - B (v - c • u))) (hJu : J u = 1) (hJv : J v ≤ 1) :
    c ≤ 1 := by
  have iterate (n : ℕ) (x y : E) (hx : P x) (hy : P y)
      (hp : P ((y - c • x) - B (y - c • x))) :
      c * J x - J y ≤ c * r ^ n * J x := by
    induction n generalizing x y with
    | zero =>
      rw [pow_zero, mul_one]
      exact sub_le_self _ (hJ y hy)
    | succ n ih =>
      have hp' : P ((B y - c • B x) - B (B y - c • B x)) := by
        simpa only [map_sub, map_smul] using hB _ hp
      have hs := hJ _ hp
      simp only [map_sub, map_smul, smul_eq_mul] at hs
      have h := ih (B x) (B y) (hB x hx) (hB y hy) hp'
      have hmul := mul_le_mul_of_nonneg_left (hdec x hx) (mul_nonneg hc (pow_nonneg hr₀ n))
      rw [pow_succ]
      linarith only [hs, h, hmul]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).const_mul c
  rw [mul_zero] at ht
  have h : c - J v ≤ 0 := by
    refine le_of_tendsto ht (Filter.Eventually.of_forall fun n => ?_)
    simpa only [hJu, mul_one] using iterate n u v hu hv hd
  exact (sub_nonpos.mp h).trans hJv

end SteklovOdd
