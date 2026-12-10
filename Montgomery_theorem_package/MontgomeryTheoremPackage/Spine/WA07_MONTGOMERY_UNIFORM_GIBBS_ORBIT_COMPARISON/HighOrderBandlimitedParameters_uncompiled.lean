import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PrimeConnectedFourthFlexibleDonor_uncompiled
import Mathlib.Algebra.Order.Archimedean.Basic

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Physical truncation exponent used by the high-order bandlimited transport. -/
def bandlimitedTruncationAlpha (δ : ℝ) : ℝ := δ / 4

/-- Zero-side logarithmic reserve retained by the paper parameter choice. -/
def bandlimitedZeroReserve (δ : ℝ) : ℝ := 3 * δ / 4

theorem bandlimitedTruncationAlpha_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < bandlimitedTruncationAlpha δ := by
  unfold bandlimitedTruncationAlpha
  linarith

theorem bandlimitedZeroReserve_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < bandlimitedZeroReserve δ := by
  unfold bandlimitedZeroReserve
  linarith

theorem bandlimitedReserve_split (δ : ℝ) :
    bandlimitedTruncationAlpha δ + bandlimitedZeroReserve δ = δ := by
  unfold bandlimitedTruncationAlpha bandlimitedZeroReserve
  ring

/--
For every positive donor reserve δ, one can choose a single fixed sinc order m
so that the physical tail exponent alpha*(2m-1) is strictly larger than one.

This is the discrete parameter choice behind the high-order bandlimited
transport; m is fixed once δ is fixed and does not grow with X or h.
-/
theorem exists_fixed_sinc_order
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, 2 ≤ m ∧
      1 < bandlimitedTruncationAlpha δ * (2 * (m : ℝ) - 1) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ + 1)
  have hδ4 : 0 < δ / 4 := by linarith
  have hm1 : (1 : ℝ) < m := by
    have hpos : 0 < 2 / δ := div_pos (by norm_num) hδ
    linarith
  have hm2 : 2 ≤ m := by
    exact_mod_cast (show (2 : ℝ) ≤ m by linarith)
  have htarget : 4 / δ < 2 * (m : ℝ) - 1 := by
    nlinarith [hm]
  have hmul :=
    mul_lt_mul_of_pos_left htarget hδ4
  have hone : (δ / 4) * (4 / δ) = 1 := by
    field_simp [hδ.ne']
  refine ⟨m, hm2, ?_⟩
  unfold bandlimitedTruncationAlpha
  rw [hone] at hmul
  exact hmul

/--
The chosen alpha spends only one quarter of the donor reserve, leaving the
strictly positive zero-side exponent 4+3δ/4.
-/
theorem donor_exponent_split (δ : ℝ) :
    (4 + bandlimitedTruncationAlpha δ) +
        bandlimitedZeroReserve δ =
      4 + δ := by
  rw [← bandlimitedReserve_split δ]
  ring

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
