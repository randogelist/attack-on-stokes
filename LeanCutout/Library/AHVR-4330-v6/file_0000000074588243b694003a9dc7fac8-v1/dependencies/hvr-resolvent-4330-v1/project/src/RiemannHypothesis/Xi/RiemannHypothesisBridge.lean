/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.GammaCancellation.PoleSet
import RiemannHypothesis.Xi.ZetaZeroBridge
import RiemannHypothesis.Xi.SignTargets

namespace OverflowResidueRH

/-- A nontrivial zeta zero is not a pullback of a Gamma pole. -/
theorem half_not_mem_gammaPoleSet_of_nontrivial_zeta_zero
    {s : ℂ} (hzeta : riemannZeta s = 0)
    (hnot_trivial : ¬ ∃ n : ℕ, s = -2 * (n + 1)) :
    s / 2 ∉ gammaPoleSet := by
  rintro ⟨n, hn⟩
  by_cases hn0 : n = 0
  · subst n
    have hs0 : s = 0 := by
      linear_combination 2 * hn
    subst s
    norm_num [riemannZeta_zero] at hzeta
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    apply hnot_trivial
    refine ⟨m, ?_⟩
    have hn' : s / 2 = -((m : ℂ) + 1) := by
      simpa using hn
    linear_combination 2 * hn'

/-- A zero of the entire xi function cannot occur at a pullback of a Gamma
pole.  Negative even points are moved by the functional equation to
`re s > 1`; the remaining pole-pullback point is `s = 0`, where xi is
`1 / 2`. -/
theorem half_not_mem_gammaPoleSet_of_entireRiemannXi_zero
    {s : ℂ} (hxi : entireRiemannXi s = 0) :
    s / 2 ∉ gammaPoleSet := by
  have hs := (entireRiemannXi_zero_re_mem_Ioo hxi).1
  exact mt half_mem_gammaPoleSet_iff.mp
    (mt Complex.Gammaℝ_eq_zero_iff.mpr (Complex.Gammaℝ_ne_zero_of_re_pos hs))

/-- The repository's remaining left-half-plane logarithmic-derivative sign
condition implies Mathlib's literal `RiemannHypothesis`.  All regularity,
Schwarz-reflection, nontriviality, exceptional-point, and zero-correspondence
obligations have been discharged; `h_sign` is the only hypothesis. -/
theorem riemannHypothesis_of_entireXi_leftHalfPlaneLogDerivSign
    (h_sign : EntireXi.leftHalfPlaneLogDerivSign) :
    RiemannHypothesis :=
  riemannHypothesis_iff_entireXiPullback_zeros_real.mpr
    (EntireXiPullback.zeros_real_of_sign h_sign)

end OverflowResidueRH
