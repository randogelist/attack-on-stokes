/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Xi.RiemannHypothesisBridge

namespace OverflowResidueRH

/-- The strict right-half-plane logarithmic-derivative condition appearing
in Lagarias's criterion. -/
def EntireXi.rightHalfPlaneStrictLogDerivSign : Prop :=
  ∀ s : ℂ, (1 / 2 : ℝ) < s.re →
    0 < ((deriv entireRiemannXi s) / entireRiemannXi s).re

/-- Punctured-domain formulation of the classical Lagarias positivity
condition. Nonvanishing is stated explicitly so the public theorem does not
depend on Lean's totalized division convention. -/
def EntireXi.LagariasPositivity : Prop :=
  ∀ s : ℂ, (1 / 2 : ℝ) < s.re →
    entireRiemannXi s ≠ 0 ∧
      0 < (logDerivativeResponse entireRiemannXi s).re

/-- The explicit nonvanishing formulation and the totalized strict sign
formulation are equivalent. Strict positivity forces the denominator to be
nonzero because division by zero is totalized to zero. -/
theorem entireXi_lagariasPositivity_iff_rightHalfPlaneStrictLogDerivSign :
    EntireXi.LagariasPositivity ↔
      EntireXi.rightHalfPlaneStrictLogDerivSign := by
  constructor
  · intro h s hs
    exact (h s hs).2
  · intro h s hs
    have hpos := h s hs
    refine ⟨?_, hpos⟩
    intro hzero
    rw [hzero, div_zero, Complex.zero_re] at hpos
    linarith

/-- Strict anti-Herglotz behavior of the critical-line pullback. -/
def EntireXiPullback.StrictAntiHerglotzSign : Prop :=
  StrictAntiHerglotzUHP (logDerivativeResponse EntireXiPullback)

/-- Differentiating `xi(1 - s) = xi(s)` gives
`xi'(1 - s) = -xi'(s)`. -/
theorem entireRiemannXi_deriv_one_sub (s : ℂ) :
    deriv entireRiemannXi (1 - s) = -deriv entireRiemannXi s := by
  have hinner : HasDerivAt (fun w : ℂ => 1 - w) (-1) s :=
    by
      convert (hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s) using 1
      all_goals first
        | rfl
        | simp only [zero_sub]
  have houter : HasDerivAt entireRiemannXi
      (deriv entireRiemannXi (1 - s)) (1 - s) :=
    (entireRiemannXi_differentiableAt (1 - s)).hasDerivAt
  have hcomp : HasDerivAt
      (fun w : ℂ => entireRiemannXi (1 - w))
      (deriv entireRiemannXi (1 - s) * (-1)) s := by
    simpa [Function.comp_def] using houter.comp s hinner
  have hfun : (fun w : ℂ => entireRiemannXi (1 - w)) = entireRiemannXi :=
    funext entireRiemannXi_one_sub
  have hderiv_fun :
      deriv (fun w : ℂ => entireRiemannXi (1 - w)) s =
        deriv entireRiemannXi s :=
    congrArg (fun f : ℂ → ℂ => deriv f s) hfun
  have hderiv :
      deriv entireRiemannXi s =
        deriv entireRiemannXi (1 - s) * (-1) := by
    rw [← hderiv_fun]
    exact hcomp.deriv
  have hderiv' :
      deriv entireRiemannXi s = -deriv entireRiemannXi (1 - s) := by
    simpa using hderiv
  have hneg := congrArg Neg.neg hderiv'
  simpa using hneg.symm

/-- Functional equation for the totalized logarithmic derivative. -/
theorem entireRiemannXi_logDeriv_one_sub (s : ℂ) :
    deriv entireRiemannXi (1 - s) / entireRiemannXi (1 - s) =
      -(deriv entireRiemannXi s / entireRiemannXi s) := by
  rw [entireRiemannXi_deriv_one_sub, entireRiemannXi_one_sub]
  ring

/-- The strict right-half-plane condition for xi is exactly the strict
anti-Herglotz condition for its critical-line pullback. The functional
equation moves the pullback's left half-plane to the classical right half. -/
theorem entireXi_rightHalfPlaneStrictLogDerivSign_iff_pullback :
    EntireXi.rightHalfPlaneStrictLogDerivSign ↔
      EntireXiPullback.StrictAntiHerglotzSign := by
  constructor
  · intro hright z hz
    rw [EntireXiPullback_logDeriv_chain_rule,
      Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, zero_add, one_mul]
    let s : ℂ := (1 / 2 : ℂ) + Complex.I * z
    have hs_left : s.re < (1 / 2 : ℝ) := by
      change ((1 / 2 : ℂ) + Complex.I * z).re < (1 / 2 : ℝ)
      rw [critical_shift_re]
      linarith
    have hone_right : (1 / 2 : ℝ) < (1 - s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have hpos := hright (1 - s) hone_right
    have hfe := congrArg Complex.re (entireRiemannXi_logDeriv_one_sub s)
    rw [Complex.neg_re] at hfe
    change (deriv entireRiemannXi s / entireRiemannXi s).re < 0
    linarith
  · intro hpull s hs
    let u : ℂ := 1 - s
    let z : ℂ := -Complex.I * (u - (1 / 2 : ℂ))
    have hu_left : u.re < (1 / 2 : ℝ) := by
      change (1 - s).re < (1 / 2 : ℝ)
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have hshift : (1 / 2 : ℂ) + Complex.I * z = u := by
      dsimp [z]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hz : 0 < z.im := by
      have hre := critical_shift_re z
      rw [hshift] at hre
      linarith
    have hneg := hpull z hz
    rw [EntireXiPullback_logDeriv_chain_rule,
      Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, zero_add, one_mul, hshift] at hneg
    have hone : 1 - u = s := by
      dsimp [u]
      ring
    have hfe := congrArg Complex.re (entireRiemannXi_logDeriv_one_sub u)
    rw [hone, Complex.neg_re] at hfe
    linarith

/-- The strict right-half-plane Lagarias sign condition implies Mathlib's
literal Riemann hypothesis, unconditionally. -/
theorem riemannHypothesis_of_entireXi_rightHalfPlaneStrictLogDerivSign
    (h : EntireXi.rightHalfPlaneStrictLogDerivSign) :
    RiemannHypothesis := by
  have hpull : EntireXiPullback.StrictAntiHerglotzSign :=
    entireXi_rightHalfPlaneStrictLogDerivSign_iff_pullback.mp h
  apply riemannHypothesis_iff_entireXiPullback_zeros_real.mpr
  exact entire_function_roots_real_of_analytic_nontrivial
    EntireXiPullback
    (fun z _hz => EntireXiPullback_analyticAt z)
    EntireXiPullback_nontrivial_holds
    (fun z hz _hz_nonzero => hpull.antiHerglotz z hz)
    (EntireXiPullback_schwarz
      (EntireRiemannXiRegularity_of_schwarz EntireXi.schwarzReflection_holds))

/-- Classical punctured-domain Lagarias positivity implies Mathlib's RH. -/
theorem riemannHypothesis_of_entireXi_lagariasPositivity
    (h : EntireXi.LagariasPositivity) :
    RiemannHypothesis :=
  riemannHypothesis_of_entireXi_rightHalfPlaneStrictLogDerivSign
    (entireXi_lagariasPositivity_iff_rightHalfPlaneStrictLogDerivSign.mp h)

end OverflowResidueRH
