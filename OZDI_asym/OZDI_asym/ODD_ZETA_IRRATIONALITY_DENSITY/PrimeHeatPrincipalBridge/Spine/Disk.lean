import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.Limit
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! Any one certified upper bound excludes poles on a closed Taylor disk. -/
set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

open OverflowResidueRH Filter

/-- Only the Euler half-plane is needed for this upper edge. -/
theorem xi_euler_nonzero {s : ℂ} (hs : 1 < s.re) : entireRiemannXi s ≠ 0 := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hg := Complex.Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hs)
  have hz : riemannZeta s ≠ 0 := by
    have h := DirichletCharacter.LFunction_ne_zero_of_one_le_re
      (1 : DirichletCharacter ℂ 1) (Or.inr hs1) hs.le
    rwa [DirichletCharacter.LFunction_modOne_eq] at h
  rw [entireRiemannXi_eq_completedRiemannZeta hs0 hs1,
    completedRiemannZeta_eq_GammaReal_mul_riemannZeta hs0 hg]
  have h1 := sub_ne_zero.mpr hs1
  simp [hs0, hs1, h1, hz, hg, sub_ne_zero.mpr (Ne.symm hs1)]

def ZeroBound (E : ℝ) : Prop :=
  0 ≤ E ∧ ∀ s : ℂ, 1/2 < s.re → entireRiemannXi s = 0 →
    s.re ≤ 1 ∧ 2 * s.re - 1 ≤ E * (s.re^2 + s.im^2)

theorem rectangle_of_bound {E T u : ℝ} (hE : ZeroBound E) (hu : 0 < u)
    (hc : E * (1 + (T + 3/2)^2) < 2*u)
    {s : ℂ} (hr : 1/2 + u ≤ s.re) (hi : |s.im| ≤ T + 3/2) :
    entireRiemannXi s ≠ 0 := by
  intro hz
  have hr' : 1/2 < s.re := by linarith only [hu, hr]
  obtain ⟨hb, hzero⟩ := hE.2 s hr' hz
  have hr2 : s.re^2 ≤ 1 := by nlinarith only [hr', hb]
  have hi2 : s.im^2 ≤ (T + 3/2)^2 := by
    have hs := pow_le_pow_left₀ (abs_nonneg s.im) hi 2
    simpa only [sq_abs] using hs
  have he := mul_le_mul_of_nonneg_left (add_le_add hr2 hi2) hE.1
  linarith only [hr, hzero, he, hc]

/-- A single certified value controls a continuum of closed disks. -/
theorem disk_of_bound {E T u : ℝ} (hE : ZeroBound E) (hu : 0 < u)
    (hc : E * (1 + (T + 3/2)^2) < 2*u)
    {t : ℝ} (ht : |t| ≤ T) {w : ℂ} (hw : ‖w‖ ≤ 3/2 - u) :
    entireRiemannXi (2 + (t : ℂ) * Complex.I + w) ≠ 0 := by
  apply rectangle_of_bound hE hu hc
  · have hl := (abs_le.mp (Complex.abs_re_le_norm w)).1
    norm_num [Complex.add_re, Complex.mul_re]
    <;> linarith only [hw, hl]
  · have hi : |t + w.im| ≤ T + 3/2 := by
      refine (abs_add_le t w.im).trans (add_le_add ht ?_)
      exact (Complex.abs_im_le_norm w).trans (by linarith only [hw, hu])
    simpa [Complex.add_im, Complex.mul_im] using hi

theorem bound_of_prefix {N : ℕ} {q : Fin N → ℝ} {E : ℝ} (h : PrefixBound q E) :
    ZeroBound E := by
  refine ⟨by simpa using h 0, ?_⟩
  intro s hs hz
  exact ⟨le_of_not_gt fun h1 => xi_euler_nonzero h1 hz, prefix_obstruction h hs hz⟩

theorem hardyDefect_bound : ZeroBound hardyDefect := by
  refine ⟨hardyDefect_nonneg, ?_⟩
  intro s hs hz
  exact ⟨le_of_not_gt fun h1 => xi_euler_nonzero h1 hz, hardyDefect_obstruction hs hz⟩

theorem Rows.corrected_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {N : ℕ} {hn : 0 < N} {U V : Fin N → H} (h : Rows hn U V) :
    ZeroBound (correctedDefect N) := by
  refine ⟨hardyDefect_nonneg.trans h.corrected_upper, ?_⟩
  intro s hs hz
  obtain ⟨h1, he⟩ := hardyDefect_bound.2 s hs hz
  exact ⟨h1, he.trans (mul_le_mul_of_nonneg_right h.corrected_upper
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))⟩

theorem Rows.trial_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {N : ℕ} {hn : 0 < N} {U V : Fin N → H} (h : Rows hn U V) (q : Fin N → ℝ) :
    ZeroBound (trialValue hn q) := by
  obtain ⟨E, hr, hle⟩ := h.trial q
  exact bound_of_prefix (hr.prefix_le hle)

theorem Rows.bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {N : ℕ} {hn : 0 < N} {U V : Fin N → H} (h : Rows hn U V) :
    ZeroBound (defect N) := by
  obtain ⟨q, E, hr, hle⟩ := h.optimal
  exact bound_of_prefix (hr.prefix_le hle)

theorem disk_of_gram {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {N : ℕ} {hn : 0 < N} {U V : Fin N → H} (h : Rows hn U V)
    {T u : ℝ} (hu : 0 < u) (hc : defect N * (1 + (T + 3/2)^2) < 2*u)
    {t : ℝ} (ht : |t| ≤ T) {w : ℂ} (hw : ‖w‖ ≤ 3/2-u) :
    entireRiemannXi (2 + (t : ℂ) * Complex.I + w) ≠ 0 :=
  disk_of_bound h.bound hu hc ht hw

end PrimeRadialHeatIsometry.PrincipalBridge

end
