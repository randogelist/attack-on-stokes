import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellFourthCorrelation_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.BandlimitedWavelet_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Coarse cumulative count port for the actual critical-line occurrence packet.

This is only O(T log T), much weaker than a Riemann--von Mangoldt remainder
estimate.  It is classical/theorem-port support, not a Montgomery research
root.
-/
def CriticalHighShellPacketCountLaw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      ((upperFourthWaveletPacket Y shell).n : ℝ) ≤
        C * (1 + upperShellHeight Y shell) *
          upperFourthLogWeight Y shell

/--
Uniform coefficient bound at the bandlimited fourth-wavelet scale.

Quadratic vanishing of the multiplier handles ordinates below h; boundedness
handles h<gamma<=2h.
-/
def CriticalHighShellCoefficientBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      ∀ i : Fin (upperFourthWaveletPacket Y shell).n,
        |((upperFourthWaveletPacket Y shell).coefficient i).sine| ≤
          C / (1 + upperShellHeight Y shell)

/-- The explicit cubic-spline wavelet supplies the coefficient bound. -/
theorem criticalHighShellCoefficientBound :
    CriticalHighShellCoefficientBound := by
  refine ⟨20, by norm_num, 1, ?_⟩
  intro Y shell hY _hActive i
  exact upperFourthWavelet_coefficient_abs_le Y shell hY i

/--
The coarse packet count and O(1/h) coefficient bound imply the square-mass
law required by the connected-fourth receiver.
-/
theorem packetCount_coefficientBound_to_squareMass
    (hCount : CriticalHighShellPacketCountLaw)
    (hCoeff : CriticalHighShellCoefficientBound) :
    CriticalHighShellSquareMassLaw := by
  obtain ⟨C₀, hC₀, N₀, hCount⟩ := hCount
  obtain ⟨C₁, hC₁, N₁, hCoeff⟩ := hCoeff
  refine ⟨C₀ * C₁ ^ 2, mul_nonneg hC₀ (sq_nonneg C₁),
    max N₀ N₁, ?_⟩
  intro Y shell hY hActive
  have hc := hCount Y shell ((le_max_left _ _).trans hY) hActive
  have ha := hCoeff Y shell ((le_max_right _ _).trans hY) hActive
  unfold upperFourthCoefficientSquareMass
  have hsum :
      ∑ i : Fin (upperFourthWaveletPacket Y shell).n,
          ((upperFourthWaveletPacket Y shell).coefficient i).sine ^ 2
        ≤
      ∑ _i : Fin (upperFourthWaveletPacket Y shell).n,
          (C₁ / (1 + upperShellHeight Y shell)) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    have hi := ha i
    have hnon : 0 ≤ C₁ / (1 + upperShellHeight Y shell) := by
      exact div_nonneg hC₁ (by positivity)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  calc
    ∑ i : Fin (upperFourthWaveletPacket Y shell).n,
        ((upperFourthWaveletPacket Y shell).coefficient i).sine ^ 2
      ≤
      ∑ _i : Fin (upperFourthWaveletPacket Y shell).n,
        (C₁ / (1 + upperShellHeight Y shell)) ^ 2 := hsum
    _ =
      ((upperFourthWaveletPacket Y shell).n : ℝ) *
        (C₁ / (1 + upperShellHeight Y shell)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp [nsmul_eq_mul]
    _ ≤
      (C₀ * (1 + upperShellHeight Y shell) *
          upperFourthLogWeight Y shell) *
        (C₁ / (1 + upperShellHeight Y shell)) ^ 2 := by
          exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ ≤
      (C₀ * C₁ ^ 2) * (upperFourthLogWeight Y shell) ^ 2 /
        (1 + upperShellHeight Y shell) := by
          have hh : 0 < 1 + upperShellHeight Y shell := by positivity
          have hL : 1 ≤ upperFourthLogWeight Y shell := by
            unfold upperFourthLogWeight
            linarith [abs_nonneg (Real.log (2 + upperShellHeight Y shell))]
          field_simp [hh.ne']
          nlinarith [hL]


/--
Consequently the only classical input needed for square mass is the coarse
packet-count law.
-/
theorem packetCount_to_squareMass
    (hCount : CriticalHighShellPacketCountLaw) :
    CriticalHighShellSquareMassLaw :=
  packetCount_coefficientBound_to_squareMass
    hCount criticalHighShellCoefficientBound

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
