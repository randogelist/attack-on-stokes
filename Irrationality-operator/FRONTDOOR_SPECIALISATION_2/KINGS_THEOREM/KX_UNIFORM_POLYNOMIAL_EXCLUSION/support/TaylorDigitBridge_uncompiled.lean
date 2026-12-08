import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.support.CoordinateIncrement_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_03.TaylorSmallEndpoint
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.supplication_04.DigitGrowth_uncompiled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Independent KX05-owned cross-inference support for KX03.
Prepared source; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.Frontdoor

/-- The remaining finite-polynomial fact. For fixed P and base code c,
its Taylor remainder is bounded by C * rho^2 on a coordinate cube of
radius rho <= 1. This is a local algebraic estimate, not the desired
KX03 digit-scale conclusion. -/
def KX05SupportLocalPolynomialQuadratic : Prop :=
  ∀ (b : ℕ) (P : ComplexPolynomial) (c : FullCode b),
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : FullCode b) (ρ : ℝ), 0 ≤ ρ → ρ ≤ 1 →
        (∀ i : DirichletLIndex,
          ‖dirichletLSeries b 1 d i - dirichletLSeries b 1 c i‖ ≤ ρ) →
        ‖polynomialReadout P d - polynomialReadout P c -
          linearDelta (polynomialGradient P c) c d‖ ≤ C * ρ^2

/-- Intermediate quadratic digit-scale estimate. -/
def KX05SupportQuadraticDigitRemainder : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (P : ComplexPolynomial) (c : FullCode b),
    ∃ C : ℝ, 0 < C ∧ ∃ J : ℕ, ∀ (j : ℕ) (d : FullCode b),
      J ≤ j → firstDifference j c d →
        ‖polynomialReadout P d - polynomialReadout P c -
          linearDelta (polynomialGradient P c) c d‖ ≤
          C * (digitScale j c d)^2

/-- Use N=1 in the growth contract to enter the unit coordinate cube,
then substitute the coordinate increment estimate. -/
theorem kx05_support_quadratic_digit_of_local
    (hSum : FullRangeSummability) (hGrowth : MaximalDigitGrowth)
    (hLocal : KX05SupportLocalPolynomialQuadratic) :
    KX05SupportQuadraticDigitRemainder := by
  intro b hb P c
  obtain ⟨C, hC, hQuad⟩ := hLocal b P c
  let D : ℝ := (7/6 : ℝ) * dirichletLBound + 1
  have hB : 0 ≤ dirichletLBound := by
    unfold dirichletLBound
    exact tsum_nonneg (fun _ => by positivity)
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨J, hJ⟩ := hGrowth b 1 hb le_rfl (1/D) (div_pos one_pos hD)
  refine ⟨C * D^2, by positivity, J, ?_⟩
  intro j d hj hdiff
  let s := digitScale j c d
  let ρ := D*s
  have hs : 0 ≤ s := kx03_digitScale_nonneg c d j
  have hsle : s ≤ variableTerm b (alphabet b 1) j :=
    kx03_digitScale_le_maximal c d j
  have hsmall : variableTerm b (alphabet b 1) j < 1/D := by
    simpa using hJ j hj
  have hρ0 : 0 ≤ ρ := mul_nonneg hD.le hs
  have hρ1 : ρ ≤ 1 := by
    have h := (lt_div_iff₀ hD).mp (hsle.trans_lt hsmall)
    change D*s ≤ 1
    rw [mul_comm]
    exact h.le
  have hcoord (i : DirichletLIndex) :
      ‖dirichletLSeries b 1 d i - dirichletLSeries b 1 c i‖ ≤ ρ := by
    apply (kx05_support_coordinate_increment hSum hb c d j hdiff i).trans
    change (7/6 : ℝ) * dirichletLBound * s ≤ D*s
    exact mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) hs
  calc
    _ ≤ C*ρ^2 := hQuad d ρ hρ0 hρ1 hcoord
    _ = C*D^2*(digitScale j c d)^2 := by dsimp [ρ,s]; ring

/-- The exact final strict Taylor scale follows from the digit quadratic
bound and maximal digit growth, with no change to KX03's contract. -/
theorem kx05_support_taylor_of_digit_quadratic
    (hGrowth : MaximalDigitGrowth)
    (hQuad : KX05SupportQuadraticDigitRemainder) : PolynomialTaylorSmall := by
  intro b hb P c N hN a ha
  obtain ⟨C, hC, Jq, hq⟩ := hQuad b hb P c
  obtain ⟨Jg, hg⟩ := hGrowth b N hb hN (a/C) (div_pos ha hC)
  refine ⟨max Jq Jg, ?_⟩
  intro j d hj hdiff
  let s := digitScale j c d
  let p : ℝ := (N : ℝ)^(2*(j+1))
  have hs : 0 < s :=
    (div_pos one_pos (denom_cast_positive b (j+1))).trans_le
      (kx03_digitScale_ge_inv_denom c d j hdiff.2)
  have hNpos : 0 < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  have hp : 0 < p := pow_pos hNpos _
  have hsp : s*p < a/C :=
    (mul_le_mul_of_nonneg_right (kx03_digitScale_le_maximal c d j) hp.le).trans_lt
      (hg j ((le_max_right _ _).trans hj))
  have hsmall : s*p*C < a := (lt_div_iff₀ hC).mp hsp
  have hstrict : C*s^2 < a*s/p := by
    apply (lt_div_iff₀ hp).mpr
    calc
      C*s^2*p = s*(s*p*C) := by ring
      _ < s*a := mul_lt_mul_of_pos_left hsmall hs
      _ = a*s := by ring
  exact (hq j d ((le_max_left _ _).trans hj) hdiff).trans_lt hstrict

/-- One local polynomial fact and the existing growth/summability inputs
suffice for the exact KX03 Taylor-small condition. -/
theorem kx05_support_taylor_of_local_quadratic
    (hSum : FullRangeSummability) (hGrowth : MaximalDigitGrowth)
    (hLocal : KX05SupportLocalPolynomialQuadratic) : PolynomialTaylorSmall :=
  kx05_support_taylor_of_digit_quadratic hGrowth
    (kx05_support_quadratic_digit_of_local hSum hGrowth hLocal)

end NumberTheory.FrontdoorSpecialisation2.Kings
