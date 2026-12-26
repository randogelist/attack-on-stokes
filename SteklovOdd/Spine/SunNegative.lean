import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! A weak maximum principle for a strictly forced integral equation.
The comparison kernel only needs a quadratic bound on the negative part. -/

namespace SteklovOdd

open Filter MeasureTheory

noncomputable def sunNeg (q : ℝ → ℝ) (x : ℝ) : ℝ := max (-q x) 0

structure SunRowIntegrable (μ : Measure ℝ) (D C : ℝ → ℝ → ℝ) (q : ℝ → ℝ) : Prop where
  rowC : ∀ᵐ x ∂μ, Integrable (fun y => C x y * q y) μ
  rowD : ∀ᵐ x ∂μ, Integrable (fun y => D x y * sunNeg q y) μ
  square : Integrable (fun x => sunNeg q x ^ 2) μ
  quad : Integrable (fun x => sunNeg q x * ∫ y, D x y * sunNeg q y ∂μ) μ

structure SunDualData (μ : Measure ℝ) (D C : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (k : ℝ) : Prop
    extends SunRowIntegrable μ D C q where
  dual : (∫ x, sunNeg q x * (∫ y, D x y * sunNeg q y ∂μ) ∂μ) ≤
    k * ∫ x, sunNeg q x ^ 2 ∂μ

theorem sun_nonneg_of_kernel {μ : Measure ℝ} {D C : ℝ → ℝ → ℝ} {q : ℝ → ℝ} {k : ℝ}
    (_hk : 0 < k)
    (hker : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0 ≤ C x y ∧ C x y ≤ D x y)
    (hstrict : ∀ᵐ x ∂μ, (∫ y, C x y * q y ∂μ) < k * q x)
    (h : SunDualData μ D C q k) :
    ∀ᵐ x ∂μ, 0 ≤ q x := by
  let w := sunNeg q
  let T (x : ℝ) := ∫ y, D x y * w y ∂μ
  let g (x : ℝ) := w x * T x - k * w x ^ 2
  have hw (x : ℝ) : 0 ≤ w x := le_max_right _ _
  have hs : ∀ᵐ x ∂μ, q x < 0 → 0 < g x := by
    filter_upwards [hker, hstrict, h.rowC, h.rowD] with x hx hlt hc hd
    intro hn
    have hu : (∫ y, -(C x y * q y) ∂μ) ≤ T x := by
      refine integral_mono_ae hc.neg hd ?_
      filter_upwards [hx] with y hy
      change -(C x y * q y) ≤ D x y * w y
      rw [← mul_neg]
      exact (mul_le_mul_of_nonneg_left (show -q y ≤ w y from le_max_left _ _) hy.1).trans
        (mul_le_mul_of_nonneg_right hy.2 (hw y))
    rw [integral_neg] at hu
    have he : w x = -q x := max_eq_left (neg_nonneg.mpr hn.le)
    have hw' : 0 < w x := (neg_pos.mpr hn).trans_eq he.symm
    have ht : k * w x < T x := by
      rw [he, mul_neg]
      exact (neg_lt_neg hlt).trans_le hu
    have hh := mul_lt_mul_of_pos_left ht hw'
    unfold g
    linarith only [hh]
  have hg : ∀ᵐ x ∂μ, 0 ≤ g x := by
    filter_upwards [hs] with x hx
    rcases lt_or_ge (q x) 0 with hn | hp
    · exact (hx hn).le
    · have he : w x = 0 := max_eq_right (neg_nonpos.mpr hp)
      simp [g, he]
  have h₁ : Integrable (fun x => w x * T x) μ := h.quad
  have h₂ : Integrable (fun x => k * w x ^ 2) μ := h.square.const_mul k
  have hi : Integrable g μ := h₁.sub h₂
  have hz : (∫ x, |g x| ∂μ) = 0 := by
    have he : (∫ x, |g x| ∂μ) = ∫ x, g x ∂μ :=
      integral_congr_ae (hg.mono fun _ hx => abs_of_nonneg hx)
    refine le_antisymm ?_ (integral_nonneg (fun _ => abs_nonneg _))
    rw [he]
    unfold g
    rw [integral_sub h₁ h₂, integral_const_mul]
    exact sub_nonpos.mpr h.dual
  have habs : (0 : ℝ → ℝ) ≤ fun x => |g x| := fun x => abs_nonneg (g x)
  have hz' : ∀ᵐ x ∂μ, |g x| = 0 :=
    (integral_eq_zero_iff_of_nonneg habs hi.abs).mp hz
  filter_upwards [hz', hs] with x hx hsx
  exact le_of_not_gt fun hn => (hsx hn).ne' (abs_eq_zero.mp hx)

#print axioms sun_nonneg_of_kernel

end SteklovOdd
