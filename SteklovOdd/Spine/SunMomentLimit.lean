import Spine.SunTraceValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-! Strong L² convergence controls the variance uniformly over the moving
boundary sets. No limit set or regularity of those sets is required. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory

private theorem sun_moment_abs {b q : ℕ → ℝ} (h : Tendsto q atTop (𝓝 0))
    (hb : ∀ n, |b n| ≤ q n) : Tendsto b atTop (𝓝 0) := by
  have hn : Tendsto (fun n => -q n) atTop (𝓝 0) := by simpa only [neg_zero] using h.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hn h
    (fun n => (abs_le.mp (hb n)).1) (fun n => (abs_le.mp (hb n)).2)

theorem sun_moment_pair_le {D S : Set ℝ} {e g : ℝ → ℝ}
    (he : MemLp e 2 (volume.restrict D)) (hg : MemLp g 2 (volume.restrict D)) (hs : S ⊆ D) :
    |∫ x in S, e x * g x| ≤
      Real.sqrt (∫ x in D, e x ^ 2) * Real.sqrt (∫ x in D, g x ^ 2) := by
  have hh : IntegrableOn (fun x => e x * g x) D := he.integrable_mul hg
  have hD : (∫ x in S, |e x * g x|) ≤ ∫ x in D, |e x * g x| :=
    setIntegral_mono_set (Integrable.abs hh)
      (Eventually.of_forall (fun _ => abs_nonneg _))
      (Eventually.of_forall (fun _ hx => hs hx))
  refine abs_integral_le_integral_abs.trans (hD.trans ?_)
  have he' : MemLp e (ENNReal.ofReal 2) (volume.restrict D) := by
    simpa only [ENNReal.ofReal_ofNat] using he
  have hg' : MemLp g (ENNReal.ofReal 2) (volume.restrict D) := by
    simpa only [ENNReal.ofReal_ofNat] using hg
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two he' hg'
  simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs, abs_mul, Real.sqrt_eq_rpow] using h

theorem sun_moment_pair_limit {D : Set ℝ} {g : ℝ → ℝ} {e : ℕ → ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict D)) (he : ∀ n, MemLp (e n) 2 (volume.restrict D))
    (hl : Tendsto (fun n => ∫ x in D, e n x ^ 2) atTop (𝓝 0))
    (S : ℕ → Set ℝ) (hs : ∀ n, S n ⊆ D) :
    Tendsto (fun n => ∫ x in S n, e n x * g x) atTop (𝓝 0) := by
  have hu := ((Real.continuous_sqrt.tendsto 0).comp hl).mul_const (Real.sqrt (∫ x in D, g x ^ 2))
  rw [Real.sqrt_zero, zero_mul] at hu
  exact sun_moment_abs hu fun n => sun_moment_pair_le (he n) hg (hs n)

private theorem sun_moment_expand {D E : Set ℝ} [IsFiniteMeasure (volume.restrict D)]
    {u f : ℝ → ℝ} (m : ℝ) (hu : MemLp u 2 (volume.restrict D))
    (hf : MemLp f 2 (volume.restrict D)) (hE : E ⊆ D) :
    sunTraceVariance m E u - sunTraceVariance m E f =
      ((∫ x in E, (u x - f x)^2) + 2 * ∫ x in E, (u x - f x) * f x) -
      ((∫ x in E, u x - f x)^2 + 2 * ((∫ x in E, u x - f x) * ∫ x in E, f x)) / m := by
  have hi : IntegrableOn u D := hu.integrable one_le_two
  have hj : IntegrableOn f D := hf.integrable one_le_two
  have hi' : IntegrableOn (fun x => u x ^ 2) D := hu.integrable_sq
  have hj' : IntegrableOn (fun x => f x ^ 2) D := hf.integrable_sq
  have hs : IntegrableOn (fun x => (u x - f x)^2) D := (hu.sub hf).integrable_sq
  have hc : IntegrableOn (fun x => (u x - f x) * f x) D := (hu.sub hf).integrable_mul hf
  have hsq : (∫ x in E, u x ^ 2) - (∫ x in E, f x ^ 2) =
      (∫ x in E, (u x - f x)^2) + 2 * ∫ x in E, (u x - f x) * f x := by
    rw [← integral_sub (hi'.mono_set hE) (hj'.mono_set hE), ← integral_const_mul,
      ← integral_add (hs.mono_set hE) ((hc.mono_set hE).const_mul 2)]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  unfold sunTraceVariance
  rw [← hsq, integral_sub (hi.mono_set hE) (hj.mono_set hE)]
  ring

theorem sun_moment_limit (m : ℝ) {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ico (0 : ℝ) (2 * Real.pi))))
    (hF : ∀ n, MemLp (F n) 2 (volume.restrict (Ico (0 : ℝ) (2 * Real.pi))))
    (hlim : Tendsto (fun n => ∫ x in Ico (0 : ℝ) (2 * Real.pi), (F n x - f x)^2)
      atTop (𝓝 0))
    (S : ℕ → Set ℝ) (hS : ∀ n, S n ⊆ Ico (0 : ℝ) (2 * Real.pi)) :
    Tendsto (fun n => sunTraceVariance m (S n) (F n) - sunTraceVariance m (S n) f)
      atTop (𝓝 0) := by
  let D := Ico (0 : ℝ) (2 * Real.pi)
  let e (n : ℕ) (x : ℝ) := F n x - f x
  have he (n : ℕ) : MemLp (e n) 2 (volume.restrict D) := (hF n).sub hf
  have hsq : Tendsto (fun n => ∫ x in S n, e n x ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => integral_nonneg (fun _ => sq_nonneg _)) ?_
    intro n
    exact setIntegral_mono_set (he n).integrable_sq
      (Eventually.of_forall (fun x => sq_nonneg (e n x)))
      (Eventually.of_forall (fun _ hx => hS n hx))
  have hc := sun_moment_pair_limit hf he hlim S hS
  have hone : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict D) := memLp_const _
  have hmean : Tendsto (fun n => ∫ x in S n, e n x) atTop (𝓝 0) := by
    simpa only [mul_one] using sun_moment_pair_limit hone he hlim S hS
  have hi : IntegrableOn f D := hf.integrable one_le_two
  have hm : Tendsto (fun n => (∫ x in S n, e n x) * ∫ x in S n, f x) atTop (𝓝 0) := by
    have hu := hmean.abs.mul_const (∫ x in D, |f x|)
    rw [abs_zero, zero_mul] at hu
    refine sun_moment_abs hu ?_
    intro n
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) (abs_nonneg _)
    exact setIntegral_mono_set (Integrable.abs hi)
      (Eventually.of_forall (fun _ => abs_nonneg _))
      (Eventually.of_forall (fun _ hx => hS n hx))
  have ht := (hsq.add (hc.const_mul 2)).sub (((hmean.pow 2).add (hm.const_mul 2)).div_const m)
  simp only [mul_zero, add_zero, zero_pow (show (2 : ℕ) ≠ 0 by decide), zero_div, sub_zero] at ht
  exact ht.congr' (Eventually.of_forall fun n => (sun_moment_expand m (hF n) hf (hS n)).symm)

#print axioms sun_moment_pair_le
#print axioms sun_moment_limit

end SteklovOdd
