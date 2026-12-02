/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.HadamardProduct.OriginMultiplicityCriterion
import RiemannHypothesis.Xi.StrictLagariasSign

/-!
# A strict Lagarias-type criterion

This module states the classical strict right-half-plane sign condition for
Mathlib's entire Riemann xi, proves its exact equivalence with the strict
anti-Herglotz condition for the critical-line pullback, and connects the
generic genus-one theorem to xi under one explicit Hadamard-factorization
package. The package permits a finite zero at the pullback origin; Schwarz
reflection derives the affine slope, and nontriviality derives the prefactor
constant's nonvanishing.

No inhabitant of the factorization package is claimed here. Consequently the
unconditional direction is still sign implies RH; the reverse direction is
conditional on the multiplicity-bearing divisor, summability, and exact
canonical-product identity packaged below.
-/

namespace OverflowResidueRH

/-- The explicit classical input package for the reverse Lagarias direction.

Besides the exact function identity, this packages a finite multiplicity at
the pullback origin and a repetition-permitting sequence of nonzero remaining
locations with inverse-square summability. The latter implies eventual escape
and hence infinitely many indexed locations. The exact equality encodes the
full divisor and its multiplicities. Nonvanishing of `C` and reality of `b`
are deliberately not fields: they are derived from the pullback's known
nontriviality and Schwarz reflection. -/
structure EntireXiPullbackExpAffineHadamardData : Type where
  originMultiplicity : ℕ
  C : ℂ
  a : ℂ
  b : ℂ
  /-- A multiplicity-bearing enumeration: repeated locations encode repeated
  zeros. This is deliberately not the subtype of distinct xi zeros. -/
  zeroLoc : ℕ → ℂ
  zeroData : NatHadamardZeroInvSqData zeroLoc
  /-- The origin factor records any central zero separately from the nonzero
  sequence. Eventual escape is derived from inverse-square summability rather
  than included as a field. -/
  factorization :
    EntireXiPullback =
      expAffineGenusOneProductWithOriginMultiplicity
        originMultiplicity C a b zeroLoc

/-- Exact factorization plus the known nontriviality of the xi pullback forces
the affine prefactor constant to be nonzero. -/
theorem EntireXiPullbackExpAffineHadamardData.constant_ne_zero
    (H : EntireXiPullbackExpAffineHadamardData) :
    H.C ≠ 0 := by
  intro hC
  obtain ⟨z, hz⟩ := EntireXiPullback_nontrivial_holds
  apply hz
  rw [H.factorization]
  simp [expAffineGenusOneProductWithOriginMultiplicity,
    expAffineGenusOneProduct, hC]

/-- The affine slope is also a consequence rather than package data: rewrite
the pullback's Schwarz reflection through the exact factorization and apply
the slope theorem for a product with arbitrary origin multiplicity. -/
theorem EntireXiPullbackExpAffineHadamardData.slope_real
    (H : EntireXiPullbackExpAffineHadamardData) :
    H.b.im = 0 := by
  have hpull_schwarz : ∀ z : ℂ,
      EntireXiPullback (star z) = star (EntireXiPullback z) :=
    EntireXiPullback_schwarz
      (EntireRiemannXiRegularity_of_schwarz EntireXi.schwarzReflection_holds)
  have hproduct_schwarz : ∀ z : ℂ,
      expAffineGenusOneProductWithOriginMultiplicity
          H.originMultiplicity H.C H.a H.b H.zeroLoc (star z) =
        star (expAffineGenusOneProductWithOriginMultiplicity
          H.originMultiplicity H.C H.a H.b H.zeroLoc z) := by
    simpa only [← H.factorization] using hpull_schwarz
  exact expAffineGenusOneProductWithOriginMultiplicity_slope_real_of_schwarz
    H.originMultiplicity H.constant_ne_zero H.zeroLoc H.zeroData
    hproduct_schwarz

/-- The factorization records a central zero exactly when the explicit origin
multiplicity is nonzero. -/
theorem EntireXiPullbackExpAffineHadamardData.center_zero_iff
    (H : EntireXiPullbackExpAffineHadamardData) :
    EntireXiPullback 0 = 0 ↔ H.originMultiplicity ≠ 0 := by
  rw [H.factorization]
  simp [expAffineGenusOneProductWithOriginMultiplicity,
    expAffineGenusOneProduct, infiniteHadamardProduct_zero,
    H.constant_ne_zero]

/-- The explicit origin exponent in the xi factorization package is exactly
the analytic order of the pullback at the origin. -/
theorem EntireXiPullbackExpAffineHadamardData.analyticOrderAt_zero
    (H : EntireXiPullbackExpAffineHadamardData) :
    analyticOrderAt EntireXiPullback 0 =
      (H.originMultiplicity : ℕ∞) := by
  rw [H.factorization]
  exact
    expAffineGenusOneProductWithOriginMultiplicity_analyticOrderAt_zero
      (C := H.C) (a := H.a) (b := H.b)
      H.originMultiplicity H.constant_ne_zero H.zeroLoc H.zeroData

/-- The origin together with the indexed nonzero locations exhausts the zero
set of the full pullback. Repeated indices carry multiplicity, but this theorem
records only set-level equality; an analytic-order theorem is separate. -/
theorem EntireXiPullbackExpAffineHadamardData.zero_iff_origin_or_exists_zeroLoc
    (H : EntireXiPullbackExpAffineHadamardData) (z : ℂ) :
    EntireXiPullback z = 0 ↔
      (z = 0 ∧ H.originMultiplicity ≠ 0) ∨
        ∃ i : ℕ, z = H.zeroLoc i := by
  rw [H.factorization]
  constructor
  · intro hzero
    rcases mul_eq_zero.mp hzero with hpow | hbase
    · left
      have hz : z = 0 := by
        by_contra hz
        exact (pow_ne_zero H.originMultiplicity hz) hpow
      refine ⟨hz, ?_⟩
      intro hm
      rw [hm] at hpow
      simp at hpow
    · right
      by_contra hindexed
      push Not at hindexed
      have hpref_ne : H.C * Complex.exp (H.a + H.b * z) ≠ 0 :=
        mul_ne_zero H.constant_ne_zero (Complex.exp_ne_zero _)
      have hprod_ne : infiniteHadamardProduct H.zeroLoc z ≠ 0 :=
        H.zeroData.toHadamardZeroInvSqSummability.infiniteProduct_ne_zero hindexed
      exact (mul_ne_zero hpref_ne hprod_ne) hbase
  · rintro (⟨rfl, hm⟩ | ⟨i, rfl⟩)
    · simp [expAffineGenusOneProductWithOriginMultiplicity, hm]
    · unfold expAffineGenusOneProductWithOriginMultiplicity
      unfold expAffineGenusOneProduct
      rw [infiniteHadamardProduct_eq_zero_at_zeroLoc H.zeroData.zero_ne i]
      simp

/-- Under the explicit affine genus-one factorization package, Mathlib's RH
is equivalent to strict anti-Herglotz behavior of the xi pullback. -/
theorem riemannHypothesis_iff_entireXiPullback_strictAntiHerglotz
    (H : EntireXiPullbackExpAffineHadamardData) :
    RiemannHypothesis ↔ EntireXiPullback.StrictAntiHerglotzSign := by
  have hpull_schwarz : ∀ z : ℂ,
      EntireXiPullback (star z) = star (EntireXiPullback z) :=
    EntireXiPullback_schwarz
      (EntireRiemannXiRegularity_of_schwarz EntireXi.schwarzReflection_holds)
  constructor
  · intro hRH
    have hreal : ∀ z : ℂ, EntireXiPullback z = 0 → z.im = 0 :=
      riemannHypothesis_iff_entireXiPullback_zeros_real.mp hRH
    have hproduct_schwarz : ∀ z : ℂ,
        expAffineGenusOneProductWithOriginMultiplicity
            H.originMultiplicity H.C H.a H.b H.zeroLoc (star z) =
          star (expAffineGenusOneProductWithOriginMultiplicity
            H.originMultiplicity H.C H.a H.b H.zeroLoc z) := by
      simpa only [← H.factorization] using hpull_schwarz
    have hproduct_zeros : ∀ z : ℂ,
        expAffineGenusOneProductWithOriginMultiplicity
            H.originMultiplicity H.C H.a H.b H.zeroLoc z = 0 →
          z.im = 0 := by
      simpa only [← H.factorization] using hreal
    have hproduct_sign :=
      (expAffineGenusOneProductWithOriginMultiplicity_strictAntiHerglotz_iff_zeros_real_of_schwarz
        H.originMultiplicity H.constant_ne_zero H.zeroLoc H.zeroData
        hproduct_schwarz).mpr hproduct_zeros
    simpa only [EntireXiPullback.StrictAntiHerglotzSign,
      ← H.factorization] using hproduct_sign
  · intro hpull
    apply riemannHypothesis_iff_entireXiPullback_zeros_real.mpr
    exact entire_function_roots_real_of_analytic_nontrivial
      EntireXiPullback
      (fun z _hz => EntireXiPullback_analyticAt z)
      EntireXiPullback_nontrivial_holds
      (fun z hz _hz_nonzero => hpull.antiHerglotz z hz)
      hpull_schwarz

/-- Conditional exact strict Lagarias criterion in its classical
right-half-plane form. Its single explicit argument is the strong data
structure above, which bundles the divisor, summability, and exact
factorization obligations; RH itself is not assumed or proved. -/
theorem riemannHypothesis_iff_entireXi_rightHalfPlaneStrictLogDerivSign
    (H : EntireXiPullbackExpAffineHadamardData) :
    RiemannHypothesis ↔ EntireXi.rightHalfPlaneStrictLogDerivSign :=
  (riemannHypothesis_iff_entireXiPullback_strictAntiHerglotz H).trans
    entireXi_rightHalfPlaneStrictLogDerivSign_iff_pullback.symm

/-- Conditional exact Lagarias criterion in an explicit punctured-domain
form, given the full xi-specific data package above. -/
theorem riemannHypothesis_iff_entireXi_lagariasPositivity
    (H : EntireXiPullbackExpAffineHadamardData) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  (riemannHypothesis_iff_entireXi_rightHalfPlaneStrictLogDerivSign H).trans
    entireXi_lagariasPositivity_iff_rightHalfPlaneStrictLogDerivSign.symm

end OverflowResidueRH
