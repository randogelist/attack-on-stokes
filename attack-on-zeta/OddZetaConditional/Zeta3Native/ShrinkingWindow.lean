import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Averaging on a shrinking height window

A fixed local `L1` bound controls a smaller symmetric interval. The error
is exactly the `L1` bound divided by the smaller interval's length.

The statements use set integrals over `Icc`, matching the literal local
`L1` statistic of the project's sharp AHVRPNT source. Integrability is
an explicit hypothesis; the proof does not use a default value of a
nonintegrable integral.

The finite cosine lemma is independent of every analytic or arithmetic
source. Identifying a literal corrected prime sum and supplying its phase
and main-term bounds remain separate obligations.
-/

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators

namespace Zeta3Native.ShrinkingWindow

/-- Average a pointwise lower bound over a positive symmetric subinterval
of `[-1,1]`, using the full interval's absolute-integral bound. -/
theorem le_add_div_of_localL1
    {D : ℝ → ℝ} {a B A W : ℝ}
    (ha : 0 < a) (haone : a ≤ 1)
    (hD : IntegrableOn D (Icc (-1 : ℝ) 1))
    (hB : (∫ t in Icc (-1 : ℝ) 1, |D t|) ≤ B)
    (hpoint : ∀ t ∈ Icc (-a) a, A ≤ W + D t) :
    A ≤ W + B / (2 * a) := by
  have hsubset : Icc (-a) a ⊆ Icc (-1 : ℝ) 1 := by
    intro t ht
    exact ⟨(neg_le_neg haone).trans ht.1, ht.2.trans haone⟩
  have habs : IntegrableOn (fun t ↦ |D t|) (Icc (-1 : ℝ) 1) := by
    unfold IntegrableOn
    simpa only [Real.norm_eq_abs] using hD.integrable.norm
  have habsSmall : IntegrableOn (fun t ↦ |D t|) (Icc (-a) a) :=
    habs.mono_set hsubset
  have hsmall : (∫ t in Icc (-a) a, |D t|) ≤ B := by
    calc
      _ ≤ ∫ t in Icc (-1 : ℝ) 1, |D t| :=
        setIntegral_mono_set habs
          (Filter.Eventually.of_forall (fun t ↦ abs_nonneg (D t)))
          hsubset.eventuallyLE
      _ ≤ B := hB
  have hlower :
      (A - W) * volume.real (Icc (-a) a) ≤
        ∫ t in Icc (-a) a, |D t| := by
    apply setIntegral_ge_of_const_le_real measurableSet_Icc
      (by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_ne_top)
    · intro t ht
      have h := hpoint t ht
      have habsD := le_abs_self (D t)
      linarith
    · exact habsSmall
  have hlength : volume.real (Icc (-a) a) = 2 * a := by
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [hlength] at hlower
  have hquot : A - W ≤ B / (2 * a) :=
    (le_div_iff₀ (by linarith : 0 < 2 * a)).2 (hlower.trans hsmall)
  linarith

/-- The continuous-on-the-closed-interval specialization supplies the
integrability hypothesis of `le_add_div_of_localL1`. -/
theorem le_add_div_of_continuousOn_localL1
    {D : ℝ → ℝ} {a B A W : ℝ}
    (ha : 0 < a) (haone : a ≤ 1)
    (hD : ContinuousOn D (Icc (-1 : ℝ) 1))
    (hB : (∫ t in Icc (-1 : ℝ) 1, |D t|) ≤ B)
    (hpoint : ∀ t ∈ Icc (-a) a, A ≤ W + D t) :
    A ≤ W + B / (2 * a) :=
  le_add_div_of_localL1 ha haone hD.integrableOn_Icc hB hpoint

/-- Nonnegative finite coefficients retain at least the factor `1 - δ`
when every cosine phase has absolute value at most `δ`. -/
theorem weighted_cosine_sum_lower
    (s : Finset ℕ) (b phase : ℕ → ℝ) {δ : ℝ}
    (hb : ∀ n ∈ s, 0 ≤ b n)
    (hphase : ∀ n ∈ s, |phase n| ≤ δ) :
    (1 - δ) * (∑ n ∈ s, b n) ≤
      ∑ n ∈ s, b n * Real.cos (phase n) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hcos : 1 - δ ≤ Real.cos (phase n) := by
    have h := Real.abs_cos_sub_cos_le (phase n) 0
    simp only [Real.cos_zero, sub_zero] at h
    have hlower := (abs_le.mp (h.trans (hphase n hn))).1
    linarith
  calc
    (1 - δ) * b n = b n * (1 - δ) := mul_comm _ _
    _ ≤ b n * Real.cos (phase n) :=
      mul_le_mul_of_nonneg_left hcos (hb n hn)

end Zeta3Native.ShrinkingWindow
