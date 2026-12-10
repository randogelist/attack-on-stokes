import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellFourthFlexibleBridge_uncompiled
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
noncomputable section

open Filter

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Paper-level asymptotic core for flexible Wick absorption.

For every positive eta, the logarithmic power which appears after multiplying
the square-mass Wick term by the target denominator is still little-o of x.
-/
theorem log_rpow_absorption_eventually (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop,
      (1 + |Real.log x|) ^ (8 + η / 2) ≤
        (2 : ℝ) ^ (8 + η / 2) * x := by
  let r : ℝ := 8 + η / 2
  have hr : 0 < r := by
    dsimp [r]
    linarith
  have hsmall :
      ∀ᶠ x : ℝ in atTop,
        ‖Real.log x ^ r‖ ≤ (1 : ℝ) * ‖x ^ (1 : ℝ)‖ :=
    (Real.isLittleO_log_rpow_rpow_atTop r (by norm_num : (0 : ℝ) < 1)).bound
      zero_lt_one
  filter_upwards [hsmall, eventually_gt_atTop (Real.exp 1)] with x hx hxe
  have hx0 : 0 < x := (Real.exp_pos 1).trans hxe
  have hlog : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt (Real.exp_pos 1)]
    exact hxe
  have hlog0 : 0 ≤ Real.log x := hlog.le.trans' (by norm_num)
  have hs : Real.log x ^ r ≤ x := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlog0 _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _),
      one_mul, Real.rpow_one] at hx
    exact hx
  have hbase : 1 + Real.log x ≤ 2 * Real.log x := by
    linarith
  have hpow :
      (1 + Real.log x) ^ r ≤ (2 * Real.log x) ^ r :=
    Real.rpow_le_rpow (by positivity) hbase hr.le
  have hmul :
      (2 * Real.log x) ^ r =
        (2 : ℝ) ^ r * Real.log x ^ r := by
    rw [Real.mul_rpow (by norm_num) hlog0]
  have hfinal :
      (1 + Real.log x) ^ r ≤ (2 : ℝ) ^ r * x := by
    calc
      _ ≤ (2 * Real.log x) ^ r := hpow
      _ = (2 : ℝ) ^ r * Real.log x ^ r := hmul
      _ ≤ (2 : ℝ) ^ r * x :=
        mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (by norm_num) _)
  simpa [abs_of_nonneg hlog0, r] using hfinal

/--
The actual flexible Wick-absorption theorem.  It is a deterministic
logarithm-versus-power estimate along the canonical shell heights and contains
no Montgomery correlation input.
-/
theorem flexibleWickGrowthAbsorption :
    ∀ η : ℝ, FlexibleWickGrowthAbsorptionAt η := by
  intro η hη C hC
  let r : ℝ := 8 + η / 2
  let p : ℝ := 4 + connectedReserveFromPair η
  have hr : 0 < r := by
    dsimp [r]
    linarith
  have hp : 0 < p := by
    dsimp [p, connectedReserveFromPair]
    linarith
  obtain ⟨R, hR⟩ :=
    eventually_atTop.1 (log_rpow_absorption_eventually η hη)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (Real.exp (max R 1))
  let K : ℝ := 2 * (2 : ℝ) ^ r
  let D : ℝ := (5 / 4 : ℝ) * C ^ 2 * K
  refine ⟨D, ?_, max N₀ 1, ?_⟩
  · dsimp [D, K]
    positivity
  · intro Y shell hY _hActive
    have hN0Y : N₀ ≤ Y := (le_max_left N₀ 1).trans hY
    have hY1 : 1 ≤ Y := (le_max_right N₀ 1).trans hY
    have hExp :
        Real.exp (max R 1) ≤ (Y : ℝ) + 2 := by
      have h₀ : Real.exp (max R 1) ≤ (N₀ : ℝ) := hN₀
      have h₁ : (N₀ : ℝ) ≤ Y := by exact_mod_cast hN0Y
      linarith
    have hYlog :
        max R 1 ≤ Real.log ((Y : ℝ) + 2) := by
      have hpos : 0 < Real.exp (max R 1) := Real.exp_pos _
      have hlog :=
        Real.log_le_log hpos hExp
      simpa using hlog
    have hlogpos : 0 < Real.log ((Y : ℝ) + 2) := by
      linarith [le_max_right R 1, hYlog]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ shell :=
      one_le_pow₀ (by norm_num)
    have hhR : R ≤ upperShellHeight Y shell := by
      unfold upperShellHeight upperBlockY
      have hm : R ≤ Real.log ((Y : ℝ) + 2) :=
        (le_max_left R 1).trans hYlog
      have hmul :
          Real.log ((Y : ℝ) + 2) ≤
            (2 : ℝ) ^ shell * Real.log ((Y : ℝ) + 2) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hpow) hlogpos.le]
      exact hm.trans hmul
    let h : ℝ := upperShellHeight Y shell
    let L : ℝ := upperFourthLogWeight Y shell
    let A : ℝ := 1 + h
    have hh0 : 0 < h := by
      dsimp [h]
      exact (upperShellHeight_one_lt Y shell hY1).trans' zero_lt_one
    have hA : 0 < A := by
      dsimp [A]
      linarith
    have hL : 0 < L := by
      dsimp [L]
      exact upperFourthLogWeight_pos Y shell
    have hxR : R ≤ 2 + h := by
      dsimp [h]
      linarith
    have hg₀ := hR (2 + h) hxR
    have hLogEq :
        1 + |Real.log (2 + h)| = L := by
      rfl
    have hg₁ :
        L ^ r ≤ (2 : ℝ) ^ r * (2 + h) := by
      simpa [hLogEq, r] using hg₀
    have h2h : 2 + h ≤ 2 * A := by
      dsimp [A]
      linarith
    have hg :
        L ^ r ≤ K * A := by
      calc
        L ^ r ≤ (2 : ℝ) ^ r * (2 + h) := hg₁
        _ ≤ (2 : ℝ) ^ r * (2 * A) :=
          mul_le_mul_of_nonneg_left h2h
            (Real.rpow_nonneg (by norm_num) _)
        _ = K * A := by
          dsimp [K]
          ring
    have hLp : 0 < L ^ p := Real.rpow_pos_of_pos hL p
    have hcombine :
        L ^ 4 * L ^ p = L ^ r := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_add hL.le]
      congr 1
      dsimp [p, r, connectedReserveFromPair]
      ring
    have hnum :
        (5 / 4 : ℝ) * C ^ 2 * (L ^ 4 * L ^ p) ≤ D * A := by
      rw [hcombine]
      calc
        (5 / 4 : ℝ) * C ^ 2 * L ^ r
            ≤ (5 / 4 : ℝ) * C ^ 2 * (K * A) :=
          mul_le_mul_of_nonneg_left hg
            (mul_nonneg (by norm_num) (sq_nonneg C))
        _ = D * A := by
          dsimp [D]
          ring
    apply (le_div_iff₀ (mul_pos hA hLp)).2
    calc
      (5 / 4 : ℝ) * (C * L ^ 2 / A) ^ 2 * (A * L ^ p)
          =
        ((5 / 4 : ℝ) * C ^ 2 * (L ^ 4 * L ^ p)) / A := by
          field_simp [hA.ne']
          ring
      _ ≤ (D * A) / A :=
        div_le_div_of_nonneg_right hnum hA.le
      _ = D := by
        field_simp [hA.ne']

/-- Packaged form consumed by the flexible pair-sum bridge. -/
theorem flexibleWickGrowthAbsorption_all
    (η : ℝ) :
    FlexibleWickGrowthAbsorptionAt η :=
  flexibleWickGrowthAbsorption η

/--
Final theoremic flexible bridge: once the classical square-mass law is
available, the flexible signed pair-sum law is the only analytical research
input needed for the real connected-fourth law.
-/
theorem flexiblePairSumLaw_to_connectedLaw_theoremic
    (hPair : CriticalHighShellCenteredPairSumFlexibleLaw)
    (hSq : CriticalHighShellSquareMassLaw) :
    CriticalHighShellFourthConnectedFlexibleLaw :=
  flexiblePairSumLaw_to_connectedLaw hPair hSq
    flexibleWickGrowthAbsorption

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
