import QQRH_PartA.Spine.Quartic
import QQRH_PartA.Spine.Cofinal

/-!
Alternative §09 route. A single coefficient must control both the zeros
and the score. No use of the RH equivalence in CX_this.
-/

set_option autoImplicit false

namespace QQRHPrimeRootArithmetic.PartA

/-- The §07 upper bound on the zero ratios, with denominators cleared. -/
def ZeroControl (B : ℝ) : Prop :=
  ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 →
    (z.re - 1 / 2) ^ 2 ≤ B * (z.im ^ 2 - (z.re - 1 / 2) ^ 2)

/-- The wedge is open, so equality in the slope bound is allowed. -/
theorem slope_of_zeroControl {B s : ℝ} (hB : 0 ≤ B)
    (hc : ZeroControl B) (hs : (s ^ 2 - 1) * B ≤ 1) :
    AngularMaster.QQRH s := by
  intro z hz0 hz1 hw hz
  have h₁ := mul_le_mul_of_nonneg_left (hc z hz0 hz1 hz) (sq_nonneg s)
  have h₂ := mul_le_mul_of_nonneg_right hs (sq_nonneg z.im)
  have hsq : |z.im| ^ 2 < (s * |z.re - 1 / 2|) ^ 2 :=
    pow_lt_pow_left₀ hw (abs_nonneg z.im) (by decide : (2 : ℕ) ≠ 0)
  rw [sq_abs, mul_pow, sq_abs] at hsq
  have h₃ := mul_lt_mul_of_pos_left hsq (by positivity : 0 < 1 + B)
  linarith only [h₁, h₂, h₃]

theorem cofinal_of_quartic {K : ℕ → ℕ} {B : ℝ}
    (hf : PrimeRootFactor16 K) (hB : 0 ≤ B)
    (hb : QuarticBounds K B) (hc : ZeroControl B) :
    RHMaster.CofinalSlopeQQRH := by
  have he := quartic_zero_of_factor16 hf hB hb
  intro M _hM
  refine ⟨M, le_rfl, slope_of_zeroControl hB hc ?_⟩
  rw [he, mul_zero]
  exact zero_le_one

/-- At the actual score only the factor projection of CX_this is used. -/
theorem cofinal_of_score_estimates {B : ℝ}
    (h : CX_this PartB.score) (hB : 0 ≤ B)
    (hb : QuarticBounds PartB.score B) (hc : ZeroControl B) :
    RHMaster.CofinalSlopeQQRH :=
  cofinal_of_quartic (K := PartB.score) h.2 hB hb hc

theorem rh_of_score_estimates {B : ℝ}
    (h : CX_this PartB.score) (hB : 0 ≤ B)
    (hb : QuarticBounds PartB.score B) (hc : ZeroControl B) :
    _root_.RiemannHypothesis :=
  rh_of_cofinal (cofinal_of_score_estimates h hB hb hc)

end QQRHPrimeRootArithmetic.PartA

#check QQRHPrimeRootArithmetic.PartA.quartic_zero_of_factor16
#check QQRHPrimeRootArithmetic.PartA.cofinal_of_score_estimates
#print axioms QQRHPrimeRootArithmetic.PartA.quartic_zero_of_factor16
#print axioms QQRHPrimeRootArithmetic.PartA.slope_of_zeroControl
#print axioms QQRHPrimeRootArithmetic.PartA.cofinal_of_score_estimates
#print axioms QQRHPrimeRootArithmetic.PartA.rh_of_score_estimates
