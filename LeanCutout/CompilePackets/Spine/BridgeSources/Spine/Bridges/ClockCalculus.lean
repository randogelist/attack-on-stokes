import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace AttackOnStokes.Bridges.ClockCalculus

open MeasureTheory Set Filter
open scoped ENNReal Interval

/-- Composition with exp preserves absolute continuity on each compact prefix. -/
theorem exp_ac {a b : ℝ} {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (f t)) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  have maps (x : ℝ) (hx : x ∈ uIcc a b) : f x ∈ Icc (-C) C := by
    simpa [Real.norm_eq_abs, abs_le] using hC x hx
  obtain ⟨K, hK⟩ := (Real.contDiff_exp.contDiffOn (n := 1) (s := Icc (-C) C)).exists_lipschitzOnWith
    (by decide) (convex_Icc _ _) isCompact_Icc
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf (ε / (K + 1)) (by positivity)
  refine ⟨δ, hδ, fun E hE hdist => ?_⟩
  have hh := h E hE hdist
  calc
    _ ≤ ∑ i ∈ Finset.range E.1, K * dist (f (E.2 i).1) (f (E.2 i).2) := by
      exact Finset.sum_le_sum fun i hi => hK.dist_le_mul _ (maps _ (hE.1 i hi).1)
        _ (maps _ (hE.1 i hi).2)
    _ = K * ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) := (Finset.mul_sum ..).symm
    _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hh.le (by positivity)
    _ < (K + 1) * (ε / (K + 1)) := by gcongr; linarith
    _ = ε := by field_simp

/-- Upper-tail integrals give the integrating weight and the future source
payment on the actual finite interval of the energy inequality. -/
noncomputable def tail (f : ℝ → ℝ) (T t : ℝ) := -(∫ r in T..t, f r)

theorem tail_eq (f : ℝ → ℝ) (T t : ℝ) : tail f T t = ∫ r in t..T, f r :=
  (intervalIntegral.integral_symm T t).symm

theorem tail_ac {f : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    AbsolutelyContinuousOnInterval (tail f b) a b :=
  (hf.absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc).neg

theorem tail_deriv {f : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt (tail f b) (-f t) t := by
  filter_upwards [hf.ae_hasDerivAt_integral] with t ht hab
  exact (ht hab b right_mem_uIcc).neg

noncomputable def budget (T : ℝ) (β y g : ℝ → ℝ) (t : ℝ) :=
  Real.exp (tail β T t) * y t + tail (fun r => Real.exp (tail β T r) * g r) T t

/-- An absolutely continuous energy with an a.e. paid differential inequality
obeys its integrated bound at every point of the closed interval. -/
theorem integrated_budget {s T κ : ℝ} (hsT : s ≤ T) (β y z g : ℝ → ℝ)
    (hy : AbsolutelyContinuousOnInterval y s T)
    (hβ : IntervalIntegrable β volume s T) (hz : IntervalIntegrable z volume s T)
    (hg : IntervalIntegrable g volume s T)
    (hpaid : ∀ᵐ r ∂volume.restrict (Ioo s T),
      deriv y r + κ * z r ≤ β r * y r + g r) :
    (∀ᵐ r ∂volume.restrict (Ioo s T),
      deriv (budget T β y g) r ≤ -κ * Real.exp (tail β T r) * z r) ∧
    ∀ t ∈ Icc s T, budget T β y g t + κ * (∫ r in s..t, Real.exp (tail β T r) * z r)
      ≤ budget T β y g s := by
  let E := fun r => Real.exp (tail β T r)
  have he : AbsolutelyContinuousOnInterval E s T := exp_ac (tail_ac hβ)
  have hz' := hz.continuousOn_mul he.continuousOn
  have hg' := hg.continuousOn_mul he.continuousOn
  have hd : AbsolutelyContinuousOnInterval (budget T β y g) s T :=
    (he.fun_mul hy).add (tail_ac hg')
  have hp := (ae_restrict_iff' measurableSet_Ioo).mp hpaid
  have derivative : ∀ᵐ r : ℝ, r ∈ Ioo s T →
      deriv (budget T β y g) r ≤ -κ * E r * z r := by
    filter_upwards [tail_deriv hβ, tail_deriv hg', hy.ae_differentiableAt, hp]
      with r h1 h2 h3 h4 hr
    have hu : r ∈ uIcc s T := uIcc_of_le hsT ▸ Ioo_subset_Icc_self hr
    have hh := (((h1 hu).exp.mul (h3 hu).hasDerivAt).add (h2 hu)).deriv
    change deriv (budget T β y g) r =
      E r * -β r * y r + E r * deriv y r + -(E r * g r) at hh
    have h := mul_le_mul_of_nonneg_left (h4 hr) (Real.exp_pos (tail β T r)).le
    rw [hh]
    dsimp only [E] at *
    nlinarith only [h]
  refine ⟨(ae_restrict_iff' measurableSet_Ioo).mpr derivative, ?_⟩
  intro t ht
  have sub : uIcc s t ⊆ uIcc s T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hsT]; exact Icc_subset_Icc le_rfl ht.2
  have hd' := hd.mono sub
  have hcmp : ∀ᵐ r ∂volume.restrict (Icc s t), deriv (budget T β y g) r ≤
      (-κ) * (E r * z r) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [derivative, volume.ae_ne s, volume.ae_ne T] with r hr hns hnT hm
    have h := hr ⟨lt_of_le_of_ne hm.1 (Ne.symm hns), lt_of_le_of_ne (hm.2.trans ht.2) hnT⟩
    simpa [mul_assoc] using h
  have hi := intervalIntegral.integral_mono_ae_restrict ht.1 hd'.intervalIntegrable_deriv
    ((hz'.mono_set sub).const_mul (-κ)) hcmp
  rw [hd'.integral_deriv_eq_sub, intervalIntegral.integral_const_mul] at hi
  change _ + κ * (∫ r in s..t, E r * z r) ≤ _
  linarith only [hi]

end AttackOnStokes.Bridges.ClockCalculus
