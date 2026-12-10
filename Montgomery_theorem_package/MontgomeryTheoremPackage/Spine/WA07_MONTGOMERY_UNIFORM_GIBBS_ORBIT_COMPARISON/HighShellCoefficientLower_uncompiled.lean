import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.BandlimitedWavelet_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
On the fixed subband 1 <= v <= 3/2, the bandlimited wavelet multiplier has
a uniform positive lower bound.
-/
theorem upperBandlimitedWaveletMultiplier_lower_subband
    {v : ℝ} (hv1 : 1 ≤ v) (hv3 : v ≤ 3 / 2) :
    (1 / 32 : ℝ) ≤ upperBandlimitedWaveletMultiplier v := by
  have hv0 : 0 ≤ v := le_trans (by norm_num) hv1
  have habsv : |v| = v := abs_of_nonneg hv0
  have hv2 : v ≤ 2 := by linarith
  have hfull : upperBandlimitedMultiplier v = 0 := by
    apply upperBandlimitedMultiplier_eq_zero_of_one_le_abs
    simpa [habsv] using hv1
  have hhalf :
      upperBandlimitedMultiplier (v / 2) =
        (1 / 4 : ℝ) * (2 - v) ^ 3 := by
    unfold upperBandlimitedMultiplier cubicBSplineProfile
    have harg : 2 * (v / 2) = v := by ring
    rw [harg, habsv]
    have hnot1 : ¬ v ≤ 1 := by
      by_cases h : v = 1
      · subst v
        norm_num
      · exact not_le.mpr (lt_of_le_of_ne hv1 (Ne.symm h))
    by_cases hEq : v = 1
    · subst v
      norm_num
    · rw [if_neg (not_le.mpr (lt_of_le_of_ne hv1 (Ne.symm hEq))), if_pos hv2]
  have hy : (1 / 2 : ℝ) ≤ 2 - v := by linarith
  have hy0 : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hpow : (1 / 2 : ℝ) ^ 3 ≤ (2 - v) ^ 3 :=
    pow_le_pow_left₀ hy0 hy 3
  unfold upperBandlimitedWaveletMultiplier
  rw [hfull, sub_zero, hhalf]
  norm_num at hpow ⊢
  nlinarith

/--
Base reciprocal-wavelet coefficient has size at least 1/(24h) on
h <= gamma <= 3h/2.
-/
theorem upperFourthWaveletBaseCoefficient_abs_lower_subband
    (Y shell : ℕ) (hY : 1 ≤ Y)
    {γ : ℝ}
    (hlow : upperShellHeight Y shell ≤ γ)
    (hhigh : γ ≤ (3 / 2 : ℝ) * upperShellHeight Y shell) :
    (1 : ℝ) / (24 * upperShellHeight Y shell) ≤
      |upperFourthWaveletBaseCoefficient Y shell γ| := by
  let h := upperShellHeight Y shell
  have hh : 0 < h := by
    dsimp [h]
    exact (upperShellHeight_one_lt Y shell hY).trans' zero_lt_one
  have hγ : 0 < γ := hh.trans_le hlow
  have hv1 : 1 ≤ γ / h := (one_le_div hh).2 hlow
  have hv3 : γ / h ≤ (3 / 2 : ℝ) := (div_le_iff₀ hh).2 hhigh
  have hw :
      (1 / 32 : ℝ) ≤
        upperBandlimitedWaveletMultiplier (γ / h) :=
    upperBandlimitedWaveletMultiplier_lower_subband hv1 hv3
  have hw0 : 0 ≤ upperBandlimitedWaveletMultiplier (γ / h) :=
    le_trans (by norm_num) hw
  unfold upperFourthWaveletBaseCoefficient
  rw [abs_div, abs_mul, abs_of_pos hγ,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hw0]
  have hγupper : γ ≤ (3 / 2 : ℝ) * h := by simpa [h] using hhigh
  have hleft :
      (1 : ℝ) / (24 * h) ≤ 2 * (1 / 32 : ℝ) / γ := by
    rw [div_le_div_iff₀ (by positivity : 0 < 24 * h) hγ]
    nlinarith
  exact hleft.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (by norm_num)) hγ.le)

/--
Actual grouped coefficient inherits the same lower bound because analytic
multiplicity is a positive integer.
-/
theorem upperFourthWavelet_coefficient_abs_lower_subband
    (Y shell : ℕ) (hY : 1 ≤ Y)
    (i : Fin (upperFourthWaveletPacket Y shell).n)
    (hlow : upperShellHeight Y shell ≤
      (upperFourthWaveletPacket Y shell).frequency i)
    (hhigh : (upperFourthWaveletPacket Y shell).frequency i ≤
      (3 / 2 : ℝ) * upperShellHeight Y shell) :
    (1 : ℝ) / (24 * upperShellHeight Y shell) ≤
      |((upperFourthWaveletPacket Y shell).coefficient i).sine| := by
  obtain ⟨s, hsγ, hscoef⟩ :=
    upperFourthGroupedCoefficientIdentity Y shell i
  have hbase :
      (1 : ℝ) / (24 * upperShellHeight Y shell) ≤
        |upperFourthWaveletBaseCoefficient Y shell s.1.im| := by
    apply upperFourthWaveletBaseCoefficient_abs_lower_subband Y shell hY
    · simpa [hsγ] using hlow
    · simpa [hsγ] using hhigh
  have hmNat : 1 ≤ analyticOrderNatAt riemannZeta s.1 :=
    zetaCriticalZero_multiplicity_pos s
  have hm : (1 : ℝ) ≤ (analyticOrderNatAt riemannZeta s.1 : ℝ) := by
    exact_mod_cast hmNat
  rw [hscoef, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (analyticOrderNatAt riemannZeta s.1 : ℝ))]
  exact hbase.trans (by
    have hb0 : 0 ≤ |upperFourthWaveletBaseCoefficient Y shell s.1.im| :=
      abs_nonneg _
    simpa [one_mul] using mul_le_mul_of_nonneg_right hm hb0)

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
