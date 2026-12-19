import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandSeries
import Mathlib.Algebra.IsPrimePow
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The WX-04 finite statistic

The polynomial only uses the completion factor and the Euler logarithm up to
the cutoff. A geometric root count in each fixed window suffices to pass to
the compact tests. The count is stated with multisets so that a multiple
zero gives the correct number of summands, even at the origin.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter LanglandsAssembly
open scoped Topology

def degree (X : ℕ) : ℕ := ⌊Real.sqrt (Real.log (X : ℝ))⌋₊

def scale (X : ℕ) : ℝ := degree X

theorem scale_nonneg (X : ℕ) : 0 ≤ scale X := Nat.cast_nonneg _

theorem scale_grows : Tendsto scale atTop atTop := by
  have hc : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hd : Tendsto degree atTop atTop := tendsto_nat_floor_atTop.comp
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hc))
  exact hc.comp hd

def sample (X : ℕ) (u : TestFunction) (z : ℂ) : ℝ :=
  max 0 (min 1 (2 - scale X * |z.re|)) * u z.im

structure EulerData where
  factor : ℂ → ℂ
  analytic : AnalyticAt ℂ factor 3
  nonzero : factor 3 ≠ 0
  logCoeff : ℕ → ℂ
  support : ∀ n, logCoeff n ≠ 0 → IsPrimePow n

namespace EulerData

variable (E : EulerData)

def germ (X : ℕ) (w : ℂ) : ℂ :=
  E.factor (3 + w) / E.factor 3 * Complex.exp
    (∑ n ∈ Finset.Icc 2 X, E.logCoeff n / (n : ℂ)^3 *
      (Complex.exp (-w * (Real.log (n : ℝ) : ℂ)) - 1))

theorem germ_zero (X : ℕ) : E.germ X 0 = 1 := by
  simp [germ, E.nonzero]

/-- The constant coefficient is one by normalization. -/
def poly (X : ℕ) : Polynomial ℂ :=
  1 + ∑ k ∈ Finset.range (degree X),
    Polynomial.C (iteratedDeriv (k + 1) (E.germ X) 0 / ((k + 1).factorial : ℂ)) *
    (Polynomial.X - Polynomial.C (5/2 : ℂ)) ^ (k + 1)

theorem eval_center (X : ℕ) : (E.poly X).eval (5/2) = 1 := by
  simp [poly, Polynomial.eval_finsetSum]

theorem poly_ne_zero (X : ℕ) : E.poly X ≠ 0 := by
  intro h
  have he := E.eval_center X
  simp [h] at he

def stat (X : ℕ) (u : TestFunction) : ℝ :=
  if 3 ≤ X then ((E.poly X).roots.map (sample X u)).sum else 0

/-- Neither the completion zeros nor any later coefficient are queried. -/
theorem stat_congr (F : EulerData) (X : ℕ) (u : TestFunction)
    (hf : E.factor = F.factor)
    (hc : ∀ n ∈ Finset.Icc 2 X, IsPrimePow n → E.logCoeff n = F.logCoeff n) :
    E.stat X u = F.stat X u := by
  have hg : E.germ X = F.germ X := by
    funext w
    unfold germ
    rw [hf]
    apply congrArg (fun t => F.factor (3 + w) / F.factor 3 * Complex.exp t)
    refine Finset.sum_congr rfl ?_
    intro n hn
    by_cases h : IsPrimePow n
    · rw [hc n hn h]
    · have he := not_ne_iff.mp (mt (E.support n) h)
      have hd := not_ne_iff.mp (mt (F.support n) h)
      rw [he, hd]
  simp only [stat, poly, hg]

end EulerData

theorem sample_zero (X j N : ℕ) (z : ℂ)
    (hout : (N : ℝ) + 1 ≤ |z.im| ∨ 2 ≤ scale X * |z.re|) :
    sample X (oddTest j N) z = 0 := by
  unfold sample
  rcases hout with ht | hx
  · have h : taper N z.im = 0 := by
      rw [taper, max_eq_left (sub_nonpos.mpr ht), min_eq_right zero_le_one]
    change _ * (taper N z.im * _) = 0
    rw [h, zero_mul, mul_zero]
  · rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hx)), zero_mul]

/-- Distance at most 1/d is enough. The circles of radius 1/d² in the
paper give this estimate for all sufficiently large cutoffs. -/
theorem near_limit (z : ℂ) (w : ℕ → ℂ)
    (near : ∀ᶠ X in atTop, scale X * ‖w X - z‖ ≤ 1) :
    Tendsto w atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [near, scale_grows.eventually (eventually_gt_atTop (1 / ε))] with X hn hx
  rw [dist_eq_norm]
  exact lt_of_not_ge fun h => ((div_lt_iff₀ hε).mp hx).not_ge
    ((mul_le_mul_of_nonneg_left h (scale_nonneg X)).trans hn)

theorem sample_limit (u : TestFunction) (z : ℂ) (w : ℕ → ℂ)
    (near : ∀ᶠ X in atTop, scale X * ‖w X - z‖ ≤ 1) :
    Tendsto (fun X => sample X u (w X)) atTop (𝓝 (if z.re = 0 then u z.im else 0)) := by
  have hw := near_limit z w near
  by_cases hz : z.re = 0
  · rw [if_pos hz]
    refine ((u.continuous.tendsto z.im).comp ((Complex.continuous_im.tendsto z).comp hw)).congr' ?_
    filter_upwards [near] with X hn
    have hr : |(w X).re| ≤ ‖w X - z‖ := by
      simpa only [Complex.sub_re, hz, sub_zero] using Complex.abs_re_le_norm (w X - z)
    have hx := (mul_le_mul_of_nonneg_left hr (scale_nonneg X)).trans hn
    change u (w X).im = sample X u (w X)
    have h1 : 1 ≤ 2 - scale X * |(w X).re| := by linarith
    rw [sample, min_eq_left h1, max_eq_right zero_le_one, one_mul]
  · rw [if_neg hz]
    have ha : Tendsto (fun X => |(w X).re|) atTop (𝓝 |z.re|) :=
      ((Complex.continuous_re.tendsto z).comp hw).abs
    have ht := scale_grows.atTop_mul_pos (abs_pos.mpr hz) ha
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (2 : ℝ))] with X hx
    rw [sample, max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hx)), zero_mul]

variable {Z : ℂ → Prop}

/-- Finite geometric input for a fixed support radius. It records the
consequence of the inner and outer Rouché counts, independently of j.
The remaining roots are outside the region where a test can contribute. -/
structure RootWindow (D : Completion Z) (E : EulerData) (N : ℕ) where
  sites : Finset D.Root
  covers : ∀ i : D.Root, |i.val.im| < (N : ℝ) + 1 → i ∈ sites
  root : ∀ i : D.Root, Fin (D.mass i) → ℕ → ℂ
  near : ∀ i ∈ sites, ∀ k, ∀ᶠ X in atTop, scale X * ‖root i k X - i.val‖ ≤ 1
  rest : ℕ → Multiset ℂ
  partition : ∀ᶠ X in atTop,
    (∀ z ∈ rest X, (N : ℝ) + 3 ≤ ‖z‖) ∧
    (E.poly X).roots =
      (∑ i ∈ sites, (Finset.univ : Finset (Fin (D.mass i))).val.map (fun k => root i k X)) + rest X

namespace RootWindow

variable {D : Completion Z} {E : EulerData} {N : ℕ} (W : RootWindow D E N)

def total (f : ℂ → ℝ) : Multiset ℂ →+ ℝ where
  toFun s := (s.map f).sum
  map_zero' := by simp
  map_add' := by
    intros
    simp [Multiset.map_add, Multiset.sum_add]

theorem total_apply (f : ℂ → ℝ) (s : Multiset ℂ) :
    total f s = (s.map f).sum := rfl

theorem decompose :
    ∀ᶠ X in atTop, ∀ f : ℂ → ℝ, total f (E.poly X).roots =
      (∑ i ∈ W.sites, ∑ k : Fin (D.mass i), f (W.root i k X)) + total f (W.rest X) := by
  filter_upwards [W.partition] with X hp
  intro f
  rw [hp.2, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [total_apply, Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum]

theorem finite_sum (j : ℕ) :
    ∀ᶠ X in atTop, E.stat X (oddTest j N) =
      ∑ i ∈ W.sites, ∑ k : Fin (D.mass i), sample X (oddTest j N) (W.root i k X) := by
  filter_upwards [W.partition, W.decompose, eventually_ge_atTop 3,
    scale_grows.eventually (eventually_ge_atTop 1)] with X hp he hx hd
  let f := sample X (oddTest j N)
  have hz : total f (W.rest X) = 0 := by
    rw [total_apply]
    apply Multiset.sum_eq_zero
    intro y hy
    obtain ⟨z, h, rfl⟩ := Multiset.mem_map.mp hy
    apply sample_zero X j N z
    by_cases ht : (N : ℝ) + 1 ≤ |z.im|
    · exact .inl ht
    · have hr : 2 ≤ |z.re| := by
        linarith [hp.1 z h, Complex.norm_le_abs_re_add_abs_im z]
      exact .inr (hr.trans (le_mul_of_one_le_left (abs_nonneg _) hd))
  rw [EulerData.stat, if_pos hx]
  change total f (E.poly X).roots = _
  exact (he f).trans (by rw [hz, add_zero])

include W in
theorem limit (j : ℕ) :
    Tendsto (fun X => E.stat X (oddTest j N)) atTop
      (𝓝 (∑' i, D.onAxis (oddTest j N) i)) := by
  have hz : ∀ i ∉ W.sites, D.onAxis (oddTest j N) i = 0 := by
    intro i hi
    by_cases hx : i.val.re = 0
    · have ht := le_of_not_gt (fun h => hi (W.covers i h))
      have htaper : taper N i.val.im = 0 := by
        rw [taper, max_eq_left (sub_nonpos.mpr ht), min_eq_right zero_le_one]
      rw [Completion.onAxis, if_pos hx]
      change _ * (taper N i.val.im * _) = 0
      rw [htaper, zero_mul, mul_zero]
    · simp [Completion.onAxis, hx]
  rw [tsum_eq_sum hz]
  have hs : Tendsto (fun X => ∑ i ∈ W.sites, ∑ k : Fin (D.mass i),
        sample X (oddTest j N) (W.root i k X)) atTop
      (𝓝 (∑ i ∈ W.sites, D.onAxis (oddTest j N) i)) := by
    refine tendsto_finsetSum W.sites (fun i hi => ?_)
    have he : D.onAxis (oddTest j N) i =
        ∑ _ : Fin (D.mass i), (if i.val.re = 0 then oddTest j N i.val.im else 0) := by
      by_cases hx : i.val.re = 0 <;> simp [Completion.onAxis, hx, nsmul_eq_mul]
    rw [he]
    exact tendsto_finsetSum Finset.univ (fun k _ =>
      sample_limit (oddTest j N) i.val (W.root i k) (W.near i hi k))
  refine hs.congr' ?_
  filter_upwards [W.finite_sum j] with X he using he.symm

end RootWindow

theorem compact_of_windows {D : Completion Z} {E : EulerData}
    (windows : ∀ N, RootWindow D E N) : D.CompactLimits E.stat :=
  fun j N => (windows N).limit j

end Secondgen.Admission.OddURH.GrandReadout

end
