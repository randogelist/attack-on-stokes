import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualZetaPackets_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Normalized centered cubic B-spline profile.

This is the standard compactly supported cubic spline normalized to value one
at zero.  It is the frequency-side profile associated, after scaling, with a
nonnegative quartic-sinc time kernel.
-/
def cubicBSplineProfile (x : ℝ) : ℝ :=
  let r := |x|
  if r ≤ 1 then
    1 - (3 / 2 : ℝ) * r ^ 2 + (3 / 4 : ℝ) * r ^ 3
  else if r ≤ 2 then
    (1 / 4 : ℝ) * (2 - r) ^ 3
  else
    0

/-- Support-normalized multiplier: support is contained in [-1,1]. -/
def upperBandlimitedMultiplier (v : ℝ) : ℝ :=
  cubicBSplineProfile (2 * v)

@[simp] theorem upperBandlimitedMultiplier_zero :
    upperBandlimitedMultiplier 0 = 1 := by
  simp [upperBandlimitedMultiplier, cubicBSplineProfile]

theorem upperBandlimitedMultiplier_eq_zero_of_one_le_abs
    {v : ℝ} (hv : 1 ≤ |v|) :
    upperBandlimitedMultiplier v = 0 := by
  unfold upperBandlimitedMultiplier cubicBSplineProfile
  have h2 : 2 ≤ |2 * v| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  by_cases hEq : |2 * v| = 2
  · have hnot1 : ¬ |2 * v| ≤ 1 := by linarith
    simp [hnot1, hEq]
  · have hgt : 2 < |2 * v| := lt_of_le_of_ne h2 (Ne.symm hEq)
    have hnot1 : ¬ |2 * v| ≤ 1 := by linarith
    have hnot2 : ¬ |2 * v| ≤ 2 := by linarith
    simp [hnot1, hnot2]

/--
Frequency wavelet multiplier m(v/2)-m(v).  It is supported in |v|<2 and
vanishes quadratically at v=0.
-/
def upperBandlimitedWaveletMultiplier (v : ℝ) : ℝ :=
  upperBandlimitedMultiplier (v / 2) - upperBandlimitedMultiplier v

/-- Local square-root terminal height from Li_105. -/
def upperFourthTerminalHeight (Y : ℕ) : ℝ :=
  Real.exp (upperBlockY Y / 2) * (upperBlockY Y) ^ 2

/-- The fixed-fourth route is needed only below the local terminal height. -/
def upperFourthActive (Y shell : ℕ) : Prop :=
  upperShellHeight Y shell < upperFourthTerminalHeight Y

/--
Actual bandlimited wavelet packet D_h=Z_(2h)-Z_h, in the reciprocal-ordinate
sine normal form used by the local upper receiver.
-/
noncomputable def upperFourthWaveletPacket
    (Y shell : ℕ) : FinitePhasePacket :=
  let h := upperShellHeight Y shell
  zetaSinePacketUpToHeight (2 * h) fun γ =>
    -2 * upperBandlimitedWaveletMultiplier (γ / h) / γ

theorem upperShellHeight_one_lt
    (Y shell : ℕ) (hY : 1 ≤ Y) :
    1 < upperShellHeight Y shell := by
  have hB : (3 : ℝ) ≤ upperBlockY Y := by
    dsimp [upperBlockY]
    exact_mod_cast (show 3 ≤ Y + 2 by omega)
  have hlog : 1 < Real.log (upperBlockY Y) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    exact Real.exp_one_lt_three.trans_le hB
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ shell := by
    exact one_le_pow₀ (by norm_num)
  unfold upperShellHeight
  nlinarith [mul_pos (by positivity : 0 < (2 : ℝ) ^ shell) hlog]

theorem upperFourthWavelet_frequency_pos
    (Y shell : ℕ)
    (i : Fin (upperFourthWaveletPacket Y shell).n) :
    0 < (upperFourthWaveletPacket Y shell).frequency i := by
  unfold upperFourthWaveletPacket
  dsimp
  exact zetaSinePacket_frequency_pos _ _ i

theorem upperFourthWavelet_frequency_le_two_mul
    (Y shell : ℕ)
    (i : Fin (upperFourthWaveletPacket Y shell).n) :
    (upperFourthWaveletPacket Y shell).frequency i ≤
      2 * upperShellHeight Y shell := by
  unfold upperFourthWaveletPacket
  dsimp
  exact zetaSinePacket_frequency_le _ _ i

/--
Ungrouped reciprocal-wavelet factor before analytic multiplicity is absorbed
into the actual distinct-zero coordinate.
-/
def upperFourthWaveletBaseCoefficient
    (Y shell : ℕ) (γ : ℝ) : ℝ :=
  -2 * upperBandlimitedWaveletMultiplier
      (γ / upperShellHeight Y shell) / γ

/--
The O(1/h) estimate applies to the BASE factor, not to the grouped actual
coefficient.  The latter equals analytic multiplicity times this factor.
-/
theorem upperFourthWaveletBaseCoefficient_abs_le
    (Y shell : ℕ) (hY : 1 ≤ Y)
    {γ : ℝ} (hγ : 0 < γ)
    (hγ2 : γ ≤ 2 * upperShellHeight Y shell) :
    |upperFourthWaveletBaseCoefficient Y shell γ| ≤
      20 / (1 + upperShellHeight Y shell) := by
  let h := upperShellHeight Y shell
  have hh : 1 < h := by
    dsimp [h]
    exact upperShellHeight_one_lt Y shell hY
  have hh0 : 0 < h := lt_trans zero_lt_one hh
  unfold upperFourthWaveletBaseCoefficient
  rw [abs_div, abs_mul, abs_of_pos hγ,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  by_cases hlow : γ ≤ h
  · have hv0 : 0 ≤ γ / h := div_nonneg hγ.le hh0.le
    have hv1 : |γ / h| ≤ 1 := by
      rw [abs_of_nonneg hv0]
      exact (div_le_one hh0).2 hlow
    have hw := upperBandlimitedWaveletMultiplier_quadratic hv1
    have hfirst :
        2 * |upperBandlimitedWaveletMultiplier (γ / h)| / γ ≤
          10 / h := by
      calc
        2 * |upperBandlimitedWaveletMultiplier (γ / h)| / γ
          ≤ 2 * (5 * (γ / h) ^ 2) / γ := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hw (by norm_num)) hγ.le
        _ = 10 * γ / h ^ 2 := by
          field_simp [hγ.ne', hh0.ne']
          ring
        _ ≤ 10 / h := by
          have hx := mul_le_mul_of_nonneg_left hlow
            (by norm_num : (0 : ℝ) ≤ 10)
          field_simp [hh0.ne'] at hx ⊢
          nlinarith
    exact hfirst.trans (by
      rw [div_le_div_iff₀ hh0 (by linarith : 0 < 1 + h)]
      nlinarith)
  · have hhigh : h < γ := lt_of_not_ge hlow
    have hm0a := upperBandlimitedMultiplier_nonneg (γ / (2 * h))
    have hm0b := upperBandlimitedMultiplier_le_one (γ / (2 * h))
    have hm1a := upperBandlimitedMultiplier_nonneg (γ / h)
    have hm1b := upperBandlimitedMultiplier_le_one (γ / h)
    have hw :
        |upperBandlimitedWaveletMultiplier (γ / h)| ≤ 1 := by
      unfold upperBandlimitedWaveletMultiplier
      have hhalf : (γ / h) / 2 = γ / (2 * h) := by
        field_simp [hh0.ne']
        ring
      rw [hhalf, abs_le]
      constructor <;> linarith
    have hfirst :
        2 * |upperBandlimitedWaveletMultiplier (γ / h)| / γ ≤
          2 / h := by
      calc
        _ ≤ 2 * 1 / γ := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hw (by norm_num)) hγ.le
        _ ≤ 2 / h := by
          exact div_le_div_of_nonneg_left (by norm_num) hh0 hhigh.le
    exact hfirst.trans (by
      rw [div_le_div_iff₀ hh0 (by linarith : 0 < 1 + h)]
      nlinarith)

/--
Multiplicity-aware coefficient identity retained as a formalization target.
The actual packet constructor in ActualZetaPackets multiplies the base factor
by analyticOrderNatAt riemannZeta at the corresponding distinct zero.
-/
def UpperFourthGroupedCoefficientIdentity : Prop :=
  ∀ Y shell : ℕ,
    ∀ i : Fin (upperFourthWaveletPacket Y shell).n,
      ∃ s : ZetaCriticalZeroUpToHeight (2 * upperShellHeight Y shell),
        s.1.im = (upperFourthWaveletPacket Y shell).frequency i ∧
        ((upperFourthWaveletPacket Y shell).coefficient i).sine =
          (analyticOrderNatAt riemannZeta s.1 : ℝ) *
            upperFourthWaveletBaseCoefficient Y shell s.1.im

/-- The actual packet constructor supplies the grouped coefficient identity. -/
theorem upperFourthGroupedCoefficientIdentity :
    UpperFourthGroupedCoefficientIdentity := by
  intro Y shell i
  let h := upperShellHeight Y shell
  let T := 2 * h
  let e := criticalZeroEquivFin T
  let s : ZetaCriticalZeroUpToHeight T := e.symm i
  refine ⟨s, ?_, ?_⟩
  · unfold upperFourthWaveletPacket zetaSinePacketUpToHeight
    dsimp [h, T, e, s]
  · unfold upperFourthWaveletPacket zetaSinePacketUpToHeight
      upperFourthWaveletBaseCoefficient
    dsimp [h, T, e, s]

/-- Squared coefficient mass of the canonical fixed-fourth wavelet packet. -/
def upperFourthCoefficientSquareMass (Y shell : ℕ) : ℝ :=
  ∑ i : Fin (upperFourthWaveletPacket Y shell).n,
    ((upperFourthWaveletPacket Y shell).coefficient i).sine ^ 2

theorem cubicBSplineProfile_nonneg (x : ℝ) :
    0 ≤ cubicBSplineProfile x := by
  unfold cubicBSplineProfile
  dsimp
  by_cases h1 : |x| ≤ 1
  · rw [if_pos h1]
    have hr0 : 0 ≤ |x| := abs_nonneg x
    have hq : 0 ≤ 1 + |x| - |x| ^ 2 := by
      have hp := mul_nonneg hr0 (sub_nonneg.mpr h1)
      nlinarith
    have hp := mul_nonneg (sub_nonneg.mpr h1) hq
    nlinarith
  · rw [if_neg h1]
    by_cases h2 : |x| ≤ 2
    · rw [if_pos h2]
      exact mul_nonneg (by norm_num) (pow_nonneg (sub_nonneg.mpr h2) 3)
    · rw [if_neg h2]

theorem cubicBSplineProfile_le_one (x : ℝ) :
    cubicBSplineProfile x ≤ 1 := by
  unfold cubicBSplineProfile
  dsimp
  by_cases h1 : |x| ≤ 1
  · rw [if_pos h1]
    have hr0 : 0 ≤ |x| := abs_nonneg x
    have h2r : 0 ≤ 2 - |x| := by linarith
    have hp := mul_nonneg (sq_nonneg |x|) h2r
    nlinarith
  · rw [if_neg h1]
    by_cases h2 : |x| ≤ 2
    · rw [if_pos h2]
      have ha0 : 0 ≤ 2 - |x| := sub_nonneg.mpr h2
      have ha1 : 2 - |x| ≤ 1 := by
        have : 1 < |x| := lt_of_not_ge h1
        linarith
      have hsq : (2 - |x|) ^ 2 ≤ 2 - |x| := by
        have hp := mul_nonneg ha0 (sub_nonneg.mpr ha1)
        nlinarith
      have hcube : (2 - |x|) ^ 3 ≤ 1 := by
        have hp := mul_nonneg (sq_nonneg (2 - |x|)) (sub_nonneg.mpr ha1)
        nlinarith
      nlinarith
    · rw [if_neg h2]
      norm_num

theorem upperBandlimitedMultiplier_nonneg (v : ℝ) :
    0 ≤ upperBandlimitedMultiplier v :=
  cubicBSplineProfile_nonneg (2 * v)

theorem upperBandlimitedMultiplier_le_one (v : ℝ) :
    upperBandlimitedMultiplier v ≤ 1 :=
  cubicBSplineProfile_le_one (2 * v)

theorem upperBandlimitedWaveletMultiplier_support
    {v : ℝ} (hv : 2 ≤ |v|) :
    upperBandlimitedWaveletMultiplier v = 0 := by
  unfold upperBandlimitedWaveletMultiplier
  have hvhalf : 1 ≤ |v / 2| := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
    linarith
  rw [upperBandlimitedMultiplier_eq_zero_of_one_le_abs hvhalf,
    upperBandlimitedMultiplier_eq_zero_of_one_le_abs (le_trans (by norm_num) hv)]
  ring

theorem upperBandlimitedWaveletMultiplier_quadratic
    {v : ℝ} (hv : |v| ≤ 1) :
    |upperBandlimitedWaveletMultiplier v| ≤ 5 * v ^ 2 := by
  by_cases hhalf : |v| ≤ (1 / 2 : ℝ)
  · unfold upperBandlimitedWaveletMultiplier upperBandlimitedMultiplier
      cubicBSplineProfile
    dsimp
    have hv2abs : |2 * v| = 2 * |v| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hvhalfabs : |2 * (v / 2)| = |v| := by ring_nf
    have h2v1 : |2 * v| ≤ 1 := by rw [hv2abs]; linarith
    rw [if_pos (by simpa [hvhalfabs] using hv),
      if_pos (by simpa [hv2abs] using h2v1)]
    have hr0 : 0 ≤ |v| := abs_nonneg v
    have hnon :
        0 ≤
          (1 - (3 / 2 : ℝ) * |v| ^ 2 + (3 / 4 : ℝ) * |v| ^ 3) -
          (1 - (3 / 2 : ℝ) * (2 * |v|) ^ 2 +
            (3 / 4 : ℝ) * (2 * |v|) ^ 3) := by
      nlinarith [mul_nonneg (sq_nonneg |v|) (by linarith : 0 ≤ (18 / 4 : ℝ) - (21 / 4) * |v|)]
    rw [abs_of_nonneg hnon, ← sq_abs]
    nlinarith [mul_nonneg (sq_nonneg |v|) (abs_nonneg v)]
  · have hm1a := upperBandlimitedMultiplier_nonneg (v / 2)
    have hm1b := upperBandlimitedMultiplier_le_one (v / 2)
    have hm2a := upperBandlimitedMultiplier_nonneg v
    have hm2b := upperBandlimitedMultiplier_le_one v
    have habs :
        |upperBandlimitedMultiplier (v / 2) -
            upperBandlimitedMultiplier v| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hvlt : (1 / 2 : ℝ) < |v| := lt_of_not_ge hhalf
    have hsq : (1 / 4 : ℝ) < v ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg v]
    unfold upperBandlimitedWaveletMultiplier
    exact habs.trans (by nlinarith)

/--
Finite analytic profile package to formalize.

All fields are elementary consequences of the explicit cubic spline formula;
the final time-kernel realization is the quartic-sinc Fourier identity.
-/
structure BandlimitedWaveletProfileFacts : Prop where
  multiplier_nonneg :
    ∀ v : ℝ, 0 ≤ upperBandlimitedMultiplier v
  multiplier_le_one :
    ∀ v : ℝ, upperBandlimitedMultiplier v ≤ 1
  wavelet_quadratic :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : ℝ, |v| ≤ 1 →
        |upperBandlimitedWaveletMultiplier v| ≤ C * v ^ 2
  wavelet_support :
    ∀ v : ℝ, 2 ≤ |v| →
      upperBandlimitedWaveletMultiplier v = 0

/-- The explicit cubic-spline carrier supplies all finite profile facts. -/
theorem bandlimitedWaveletProfileFacts : BandlimitedWaveletProfileFacts where
  multiplier_nonneg := upperBandlimitedMultiplier_nonneg
  multiplier_le_one := upperBandlimitedMultiplier_le_one
  wavelet_quadratic := ⟨5, by norm_num, fun _ hv =>
    upperBandlimitedWaveletMultiplier_quadratic hv⟩
  wavelet_support := fun _ hv =>
    upperBandlimitedWaveletMultiplier_support hv

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
