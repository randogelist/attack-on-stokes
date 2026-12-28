import XRegular
import Ramanujanse.T3Liouville.Spine.Statement
import Ramanujanse.T3Liouville.Spine.Contraction
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.Basic

/-! Real coordinates of the native spherical Galerkin equation.
Outside the cutoff the coefficient path is zero at all forward times.
The same zero extension is used for its derivative. -/

noncomputable section

set_option autoImplicit false

open Set Filter SingularClosure MethbokeAddon.EhrenfestObstruction
open scoped Topology

namespace T3Liouville

theorem axis_deriv (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ)
    (t : ℝ) (ht : 0 < t) (i : Axis) :
    HasDerivAt (fun s => readAxis ((canonicalFamily ν hν a n).coeff s) i)
      (fieldAxis ν n ((canonicalFamily ν hν a n).coeff t) i) t := by
  let g := canonicalFamily ν hν a n
  unfold fieldAxis
  by_cases hk : i.1 ∈ cutoffModes (n + 1)
  · rw [if_pos hk]
    have hd := (g.equation t ht.le i.1 hk i.2.1).hasDerivAt (Ici_mem_nhds ht)
    by_cases hb : i.2.2 = true
    · simp only [readAxis, if_pos hb]
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
    · simp only [readAxis, if_neg hb]
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  · rw [if_neg hk]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ge_nhds ht] with s hs
    change readAxis (g.coeff s) i = 0
    simp [readAxis, g.mode_support s hs i.1 hk i.2.1]

theorem axis_continuous (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (n : ℕ) (i : Axis) :
    ContinuousOn (fun s => readAxis ((canonicalFamily ν hν a n).coeff s) i)
      (Ici 0) := by
  have hc := (canonicalFamily ν hν a n).coefficient_continuous i.1 i.2.1
  by_cases hb : i.2.2 = true
  · simp only [readAxis, if_pos hb]
    exact Complex.continuous_im.comp_continuousOn hc
  · simp only [readAxis, if_neg hb]
    exact Complex.continuous_re.comp_continuousOn hc

private theorem axis_sq_le_energy {ν : ℝ} {a : Field} {N : ℕ}
    (g : GalerkinSolution ν a N) {s : ℝ} (hs : 0 ≤ s) (i : Axis) :
    readAxis (g.coeff s) i ^ 2 ≤ coefficientEnergy N (g.coeff s) := by
  by_cases hk : i.1 ∈ cutoffModes N
  · calc
      readAxis (g.coeff s) i ^ 2 ≤ Complex.normSq (g.coeff s i.1 i.2.1) := by
        rw [sq, readAxis]
        split
        · exact Complex.im_sq_le_normSq _
        · exact Complex.re_sq_le_normSq _
      _ ≤ ∑ j : Fin 3, Complex.normSq (g.coeff s i.1 j) :=
        Finset.single_le_sum (f := fun j => Complex.normSq (g.coeff s i.1 j))
          (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i.2.1)
      _ ≤ coefficientEnergy N (g.coeff s) :=
        Finset.single_le_sum (f := fun k => ∑ j : Fin 3, Complex.normSq (g.coeff s k j))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) hk
  · have hz : readAxis (g.coeff s) i = 0 := by
      simp [readAxis, g.mode_support s hs i.1 hk i.2.1]
    rw [hz, sq, zero_mul]
    exact coefficientEnergy_nonneg _ _

theorem axis_decay (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (n : ℕ) (i : Axis) :
    Tendsto (fun s => readAxis ((canonicalFamily ν hν a n).coeff s) i)
      atTop (𝓝 0) := by
  let g := canonicalFamily ν hν a n
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hν' : 0 < 2 * ν := mul_pos zero_lt_two hν
  have he : 0 < 2 * ν * ε ^ 2 := mul_pos hν' (pow_pos hε 2)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_gt_atTop (coefficientEnergy (n + 1) (g.coeff 0) / (2 * ν * ε ^ 2))]
    with s hs hlarge
  have hb : 2 * ν * s * coefficientEnergy (n + 1) (g.coeff s) < 2 * ν * s * ε ^ 2 := by
    calc
      _ ≤ coefficientEnergy (n + 1) (g.coeff 0) := energy_time_bound hν g hs.le
      _ < s * (2 * ν * ε ^ 2) := (div_lt_iff₀ he).mp hlarge
      _ = _ := by rw [← mul_assoc, mul_comm s (2 * ν)]
  change dist (readAxis (g.coeff s) i) 0 < ε
  rw [Real.dist_eq, sub_zero]
  by_contra hn
  have hsq : ε ^ 2 ≤ readAxis (g.coeff s) i ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hε.le (le_of_not_gt hn) 2
  exact (not_le_of_gt hb) (mul_le_mul_of_nonneg_left
    (hsq.trans (axis_sq_le_energy g hs.le i)) (mul_pos hν' hs).le)

end T3Liouville
end
