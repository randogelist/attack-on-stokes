import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PrimeConnectedFourthDonor_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Choose explicit Gevrey and transport-loss exponents from any prime-side
logarithmic reserve delta>0.

The Li_108 compact-wavelet transport requires exponent
  4 + a + eps
with a>1 and eps>0.  Taking a=1+delta/4 and eps=delta/4 spends only
5+delta/2, leaving delta/2 of the donor's 5+delta reserve.
-/
def transportGevreyIndex (δ : ℝ) : ℝ := 1 + δ / 4

def transportAuxLoss (δ : ℝ) : ℝ := δ / 4

def transportRequiredLogExponent (δ : ℝ) : ℝ :=
  4 + transportGevreyIndex δ + transportAuxLoss δ

def transportReserve (δ : ℝ) : ℝ :=
  (5 + δ) - transportRequiredLogExponent δ

theorem transportGevreyIndex_gt_one {δ : ℝ} (hδ : 0 < δ) :
    1 < transportGevreyIndex δ := by
  unfold transportGevreyIndex
  linarith

theorem transportAuxLoss_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < transportAuxLoss δ := by
  unfold transportAuxLoss
  linarith

theorem transportRequiredLogExponent_eq (δ : ℝ) :
    transportRequiredLogExponent δ = 5 + δ / 2 := by
  unfold transportRequiredLogExponent transportGevreyIndex transportAuxLoss
  ring

theorem transportReserve_eq (δ : ℝ) :
    transportReserve δ = δ / 2 := by
  rw [transportReserve, transportRequiredLogExponent_eq]
  ring

theorem transportReserve_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < transportReserve δ := by
  rw [transportReserve_eq]
  linarith

theorem transportRequiredLogExponent_lt_donor
    {δ : ℝ} (hδ : 0 < δ) :
    transportRequiredLogExponent δ < 5 + δ := by
  rw [transportRequiredLogExponent_eq]
  linarith

/--
A natural zero-side reserve left after paying the compact-wavelet transport.
Any smaller positive choice can be used by the local-reproduction receiver.
-/
def zeroSideReserveFromPrime (δ : ℝ) : ℝ := δ / 4

theorem zeroSideReserveFromPrime_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < zeroSideReserveFromPrime δ := by
  unfold zeroSideReserveFromPrime
  linarith

theorem four_add_zeroSideReserve_lt_transportRequired
    {δ : ℝ} (hδ : 0 < δ) :
    4 + zeroSideReserveFromPrime δ <
      transportRequiredLogExponent δ := by
  rw [transportRequiredLogExponent_eq]
  unfold zeroSideReserveFromPrime
  linarith

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
