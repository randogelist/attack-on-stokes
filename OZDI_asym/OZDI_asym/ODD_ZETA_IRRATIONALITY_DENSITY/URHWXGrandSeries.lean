import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandDivisor
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# From a real partial fraction expansion and compact tests to WX-04

The full sequence is fixed by the completion. The arithmetic sequence is
the ordered limit of the supplied finite statistics. The two analytic
inputs concern the full series and compact tests separately. The gap and
kernel integrability follow from those inputs.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter MeasureTheory LanglandsAssembly LanglandsAssembly.PLSIAxiomatic
open scoped ENNReal Topology

/-- First the prime cutoff, then the support radius. -/
def arithmetic (P : ℕ → TestFunction → ℝ) (j : ℕ) : ℝ :=
  limUnder atTop (fun N => limUnder atTop (fun X => P X (oddTest j N)))

/-- The primeStatistic type alone permits this example at every fixed test.
The value of a totalized limit cannot stand in for convergence. -/
theorem oscillating_no_limit (j N : ℕ) (a : ℝ) :
    ¬ Tendsto (fun X : ℕ => (-1 : ℝ)^X * oddTest j N 0) atTop (𝓝 a) := by
  intro h
  have hc : 0 < oddTest j N 0 := by
    have ht : 1 ≤ (N : ℝ) + 1 - |(0 : ℝ)| := by simp
    change 0 < taper N 0 * criticalResolventWeight (oddAnchor j) 0
    rw [taper, min_eq_left (ht.trans (le_max_right _ _)), one_mul, criticalResolventWeight]
    have hb := oddAnchor_pos j
    positivity
  have h₁ : Tendsto (fun X : ℕ => (-1 : ℝ)^(X + 1) * oddTest j N 0) atTop (𝓝 a) :=
    h.comp (tendsto_add_atTop_nat 1)
  have h₂ : Tendsto (fun X : ℕ => (-1 : ℝ)^(X + 1) * oddTest j N 0) atTop (𝓝 (-a)) := by
    simpa only [pow_succ, mul_neg_one, neg_mul] using h.neg
  have ha : a = 0 := by linarith [tendsto_nhds_unique h₁ h₂]
  have habs : Tendsto (fun _ : ℕ => oddTest j N 0) atTop (𝓝 |a|) := by
    simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hc] using h.abs
  have he : |a| = oddTest j N 0 := tendsto_nhds_unique habs tendsto_const_nhds
  rw [ha, abs_zero] at he
  exact hc.ne he

namespace Completion

variable {Z : ℂ → Prop} (D : Completion Z)

/-- The normalized real logarithmic derivative. -/
def full (j : ℕ) : ℝ :=
  (deriv D.H (oddAnchor j : ℂ) / D.H (oddAnchor j : ℂ)).re

theorem anchor_left (j : ℕ) (i : D.Root) : i.val.re < oddAnchor j := by
  have h := D.strip i.val i.property
  unfold oddAnchor
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem anchor_nonzero (j : ℕ) : D.H (oddAnchor j : ℂ) ≠ 0 := by
  intro h
  have hlt := D.anchor_left j ⟨_, h⟩
  exact (lt_irrefl (oddAnchor j)) hlt

def pole (j : ℕ) (i : D.Root) : ℝ :=
  (D.mass i : ℝ) * ((oddAnchor j - i.val.re) /
    ((oddAnchor j - i.val.re)^2 + i.val.im^2))

def off (j : ℕ) (i : D.Root) : ℝ :=
  (D.mass i : ℝ) * axisKernel (oddAnchor j) (D.point i)

def onAxis (u : ℝ → ℝ) (i : D.Root) : ℝ :=
  if i.val.re = 0 then (D.mass i : ℝ) * u i.val.im else 0

def critical (j : ℕ) : D.Root → ℝ :=
  D.onAxis (criticalResolventWeight (oddAnchor j))

/-- The real Poisson expansion for all zeros with their true orders.
There is no prime comparison in this hypothesis. -/
def FullExpansion : Prop := ∀ j, HasSum (D.pole j) (D.full j)

/-- The compact-test statement for the critical zeros alone. -/
def CompactLimits (P : ℕ → TestFunction → ℝ) : Prop :=
  ∀ j N, Tendsto (fun X => P X (oddTest j N)) atTop
    (𝓝 (∑' i, D.onAxis (oddTest j N) i))

theorem split_pole (j : ℕ) (i : D.Root) :
    D.pole j i = D.off j i + D.critical j i := by
  have hl := D.anchor_left j i
  by_cases h : i.val.re = 0
  · simp [pole, off, critical, onAxis, point, axisKernel, h, criticalResolventWeight]
  · simp [pole, off, critical, onAxis, point, axisKernel, h, hl]

theorem off_nonneg (j : ℕ) (i : D.Root) : 0 ≤ D.off j i :=
  mul_nonneg (Nat.cast_nonneg _) (axisKernel_nonneg _ _)

theorem critical_nonneg (j : ℕ) (i : D.Root) : 0 ≤ D.critical j i := by
  unfold critical onAxis
  split
  · exact mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (oddAnchor_pos j).le (by positivity))
  · exact le_rfl

theorem critical_summable (h : D.FullExpansion) (j : ℕ) : Summable (D.critical j) := by
  refine Summable.of_nonneg_of_le (D.critical_nonneg j) (fun i => ?_) (h j).summable
  rw [D.split_pole]
  exact le_add_of_nonneg_left (D.off_nonneg j i)

theorem off_summable (h : D.FullExpansion) (j : ℕ) : Summable (D.off j) := by
  refine Summable.of_nonneg_of_le (D.off_nonneg j) (fun i => ?_) (h j).summable
  rw [D.split_pole]
  exact le_add_of_nonneg_right (D.critical_nonneg j i)

theorem integrable (h : D.FullExpansion) (j : ℕ) :
    Integrable (axisKernel (oddAnchor j)) D.divisor := by
  letI : Countable D.Root := D.countable
  unfold divisor
  refine integrable_sum_dirac (fun i => ENNReal.natCast_ne_top (D.mass i)) ?_
  refine (D.off_summable h j).congr ?_
  intro i
  simp only [off, ENNReal.toReal_natCast, Real.norm_of_nonneg (axisKernel_nonneg _ _)]

theorem off_integral (j : ℕ) :
    (∫ p, axisKernel (oddAnchor j) p ∂D.divisor) = ∑' i, D.off j i := by
  letI : Countable D.Root := D.countable
  unfold divisor
  rw [integral_sum_dirac (fun i => ENNReal.natCast_ne_top (D.mass i))]
  simp only [ENNReal.toReal_natCast, smul_eq_mul, off]

theorem test_bound (j N : ℕ) (i : D.Root) :
    ‖D.onAxis (oddTest j N) i‖ ≤ D.critical j i := by
  unfold critical onAxis
  by_cases he : i.val.re = 0
  · rw [if_pos he, if_pos he]
    obtain ⟨h0, h1⟩ := oddTest_bounds j N i.val.im
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) h0)]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  · simp [he]

theorem test_limit (h : D.FullExpansion) (j : ℕ) :
    Tendsto (fun N => ∑' i, D.onAxis (oddTest j N) i) atTop
      (𝓝 (∑' i, D.critical j i)) := by
  refine tendsto_tsum_of_dominated_convergence
    (f := fun N => D.onAxis (oddTest j N)) (g := D.critical j)
    (D.critical_summable h j) ?_ (Eventually.of_forall (D.test_bound j))
  intro i
  by_cases he : i.val.re = 0
  · simpa only [critical, onAxis, if_pos he] using
      (oddTest_tendsto j i.val.im).const_mul (D.mass i : ℝ)
  · simp [critical, onAxis, he, tendsto_const_nhds]

variable {P : ℕ → TestFunction → ℝ}

theorem arithmetic_eq (h : D.FullExpansion) (hp : D.CompactLimits P) (j : ℕ) :
    arithmetic P j = ∑' i, D.critical j i := by
  have he : (fun N => limUnder atTop (fun X => P X (oddTest j N))) =
      (fun N => ∑' i, D.onAxis (oddTest j N) i) := by
    funext N
    exact (hp j N).limUnder_eq
  unfold arithmetic
  rw [he]
  exact (D.test_limit h j).limUnder_eq

theorem gap (h : D.FullExpansion) (hp : D.CompactLimits P) (j : ℕ) :
    D.full j - arithmetic P j = ∫ p, axisKernel (oddAnchor j) p ∂D.divisor := by
  rw [D.arithmetic_eq h hp j, D.off_integral j, sub_eq_iff_eq_add]
  have hs := (D.off_summable h j).hasSum.add (D.critical_summable h j).hasSum
  exact (h j).unique (hs.congr_fun (D.split_pole j))

def readout (h : D.FullExpansion) (hp : D.CompactLimits P) :
    AxisReadout Z oddAnchor D.full (arithmetic P) :=
  D.centered.odd_readout D.bound (D.integrable h 0) (D.gap h hp)

/-- Transfer only at each fixed test. No uniformity in either j or N. -/
theorem transfer {Q : ℕ → TestFunction → ℝ} (hp : D.CompactLimits P)
    (h : ∀ j N, Tendsto (fun X => Q X (oddTest j N) - P X (oddTest j N))
      atTop (𝓝 0)) : D.CompactLimits Q := by
  intro j N
  simpa only [zero_add, sub_add_cancel] using (h j N).add (hp j N)

end Completion

end Secondgen.Admission.OddURH.GrandReadout

end
