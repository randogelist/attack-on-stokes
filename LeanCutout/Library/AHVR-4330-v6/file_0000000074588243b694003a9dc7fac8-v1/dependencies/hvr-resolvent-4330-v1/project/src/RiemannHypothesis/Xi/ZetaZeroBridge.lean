/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.NumberTheory.LSeries.Nonvanishing
import RiemannHypothesis.Xi.FunctionalEquation

/-!
# The zero set of the entire Riemann xi function

This module proves, without an auxiliary correspondence hypothesis, that the
zeros of `entireRiemannXi` are exactly Mathlib's nontrivial zeros of
`riemannZeta`.  It then identifies Mathlib's `RiemannHypothesis` with the
statement that every zero of `entireRiemannXi` lies on the critical line.

The points at which the raw Gamma-factor formula is totalized require some
care.  At `s = 0` the entire xi function is `1 / 2`.  At a negative even
integer, its functional equation moves the value to the zero-free half-plane
`1 < re s`.  Thus no cancellation fact is smuggled into the zero
correspondence as an assumption.
-/

namespace OverflowResidueRH

open Complex
open Filter Topology

/-- The pointwise predicate used by Mathlib's definition of the Riemann
hypothesis: a zeta zero which is neither a trivial negative-even zero nor the
totalized value at `s = 1`. -/
def IsMathlibNontrivialZetaZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧
    (¬ ∃ n : ℕ, s = -2 * (n + 1)) ∧
    s ≠ 1

/-- The entire xi function is nonzero at `s = 0`. -/
theorem entireRiemannXi_zero_ne :
    entireRiemannXi 0 ≠ 0 := by
  norm_num [entireRiemannXi]

/-- The entire xi function is nonzero at `s = 1`. -/
theorem entireRiemannXi_one_ne :
    entireRiemannXi 1 ≠ 0 := by
  norm_num [entireRiemannXi]

private theorem xi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : entireRiemannXi s ≠ 0 := by
  by_cases hs1 : s = 1
  · simpa only [hs1] using entireRiemannXi_one_ne
  have hpos := zero_lt_one.trans_le hs
  exact mt (entireRiemannXi_eq_zero_iff_riemannZeta_eq_zero (Complex.ne_zero_of_re_pos hpos)
    hs1 (Complex.Gammaℝ_ne_zero_of_re_pos hpos)).mp (riemannZeta_ne_zero_of_one_le_re hs)

/-- The entire xi function has no zeros in the half-plane `1 < re s`. -/
theorem entireRiemannXi_ne_zero_of_one_lt_re
    {s : ℂ} (hs : 1 < s.re) :
    entireRiemannXi s ≠ 0 :=
  xi_ne_zero_of_one_le_re hs.le

/-- Negative-even trivial zeta zeros are not zeros of the entire xi function.
The functional equation moves them to the zero-free half-plane. -/
theorem entireRiemannXi_neg_two_mul_nat_add_one_ne_zero (n : ℕ) :
    entireRiemannXi (-2 * ((n : ℂ) + 1)) ≠ 0 := by
  rw [← entireRiemannXi_one_sub]
  apply entireRiemannXi_ne_zero_of_one_lt_re
  norm_num [Complex.sub_re, Complex.mul_re, Complex.add_re]
  exact_mod_cast Nat.zero_lt_succ n

/-- Every zero of the entire xi function lies strictly inside the critical
strip.  The right boundary follows from zeta nonvanishing on `re s ≥ 1`; the
left boundary follows by reflecting with the xi functional equation. -/
theorem entireRiemannXi_zero_re_mem_Ioo
    {s : ℂ} (hxi : entireRiemannXi s = 0) :
    s.re ∈ Set.Ioo (0 : ℝ) 1 := by
  have right {z : ℂ} (hz : entireRiemannXi z = 0) : z.re < 1 :=
    lt_of_not_ge (fun h => xi_ne_zero_of_one_le_re h hz)
  have href : (1 - s).re < 1 := right (by rwa [entireRiemannXi_one_sub])
  rw [Complex.sub_re, Complex.one_re] at href
  exact ⟨by linarith, right hxi⟩

/-- A zero of the entire xi function is not the totalized point `s = 1`. -/
theorem ne_one_of_entireRiemannXi_zero
    {s : ℂ} (hxi : entireRiemannXi s = 0) :
    s ≠ 1 := by
  rintro rfl
  exact entireRiemannXi_one_ne hxi

/-- Every zero of the entire xi function is a zero of Mathlib's Riemann zeta
function. -/
theorem riemannZeta_eq_zero_of_entireRiemannXi_zero
    {s : ℂ} (hxi : entireRiemannXi s = 0) :
    riemannZeta s = 0 := by
  have hs := (entireRiemannXi_zero_re_mem_Ioo hxi).1
  exact (entireRiemannXi_eq_zero_iff_riemannZeta_eq_zero (Complex.ne_zero_of_re_pos hs)
    (ne_one_of_entireRiemannXi_zero hxi) (Complex.Gammaℝ_ne_zero_of_re_pos hs)).mp hxi

/-- A zero of the entire xi function is not a trivial negative-even zeta
zero. -/
theorem not_trivial_of_entireRiemannXi_zero
    {s : ℂ} (hxi : entireRiemannXi s = 0) :
    ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
  rintro ⟨n, rfl⟩
  exact entireRiemannXi_neg_two_mul_nat_add_one_ne_zero n hxi

/-- Every Mathlib-nontrivial zeta zero is a zero of the entire xi function. -/
theorem entireRiemannXi_eq_zero_of_nontrivial_zeta_zero
    {s : ℂ} (hzeta : riemannZeta s = 0)
    (hnot_trivial : ¬ ∃ n : ℕ, s = -2 * (n + 1))
    (hs1 : s ≠ 1) :
    entireRiemannXi s = 0 := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num [riemannZeta_zero] at hzeta
  have hG : Complex.Gammaℝ s ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    cases n with
    | zero => exact hs0 (by simpa using hn)
    | succ n => exact hnot_trivial ⟨n, by simpa [Nat.cast_succ, neg_mul] using hn⟩
  exact (entireRiemannXi_eq_zero_iff_riemannZeta_eq_zero hs0 hs1 hG).mpr hzeta

/-- The zeros of the entire xi function are exactly the nontrivial zeros in
Mathlib's formulation of the Riemann hypothesis. -/
theorem entireRiemannXi_eq_zero_iff_mathlib_nontrivial_zeta_zero
    {s : ℂ} :
    entireRiemannXi s = 0 ↔ IsMathlibNontrivialZetaZero s := by
  constructor
  · intro hxi
    exact ⟨riemannZeta_eq_zero_of_entireRiemannXi_zero hxi,
      not_trivial_of_entireRiemannXi_zero hxi,
      ne_one_of_entireRiemannXi_zero hxi⟩
  · rintro ⟨hzeta, hnot_trivial, hs1⟩
    exact entireRiemannXi_eq_zero_of_nontrivial_zeta_zero hzeta hnot_trivial hs1

/-- Mathlib's Riemann hypothesis is exactly the assertion that all zeros of
the entire xi function lie on the critical line. -/
theorem riemannHypothesis_iff_entireRiemannXi_zeros_on_critical_line :
    RiemannHypothesis ↔
      ∀ s : ℂ, entireRiemannXi s = 0 → s.re = 1 / 2 := by
  constructor
  · intro hRH s hxi
    exact hRH s
      (riemannZeta_eq_zero_of_entireRiemannXi_zero hxi)
      (not_trivial_of_entireRiemannXi_zero hxi)
      (ne_one_of_entireRiemannXi_zero hxi)
  · intro hxi s hzeta hnot_trivial hs1
    exact hxi s
      (entireRiemannXi_eq_zero_of_nontrivial_zeta_zero
        hzeta hnot_trivial hs1)

/-- Pulling the entire xi function back along `s = 1 / 2 + I * z`
turns Mathlib's Riemann hypothesis into the literal real-rootedness of
`EntireXiPullback`. -/
theorem riemannHypothesis_iff_entireXiPullback_zeros_real :
    RiemannHypothesis ↔
      ∀ z : ℂ, EntireXiPullback z = 0 → z.im = 0 := by
  rw [riemannHypothesis_iff_entireRiemannXi_zeros_on_critical_line]
  constructor
  · intro hcritical z hz
    have hline := hcritical
      ((1 / 2 : ℂ) + Complex.I * z) hz
    rw [critical_shift_re] at hline
    linarith
  · intro hreal s hs
    let z : ℂ := -Complex.I * (s - (1 / 2 : ℂ))
    have hshift : (1 / 2 : ℂ) + Complex.I * z = s := by
      dsimp [z]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hz : EntireXiPullback z = 0 := by
      unfold EntireXiPullback
      rw [hshift]
      exact hs
    have him : z.im = 0 := hreal z hz
    have hre := critical_shift_re z
    rw [hshift, him] at hre
    simpa using hre

end OverflowResidueRH
