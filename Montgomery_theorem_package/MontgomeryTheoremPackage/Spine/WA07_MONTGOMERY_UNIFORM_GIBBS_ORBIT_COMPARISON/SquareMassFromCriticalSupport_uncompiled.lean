import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ClassicalZeroCountPort_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ZeroCountSquareMass_uncompiled

set_option autoImplicit false
noncomputable section

open Filter

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Distinct critical-line zero coordinates are bounded by the
multiplicity-weighted critical zero count at the same height. -/
theorem criticalZeroCoordinateCard_le_count (T : ℝ) :
    Fintype.card (ZetaCriticalZeroUpToHeight T) ≤
      criticalZeroCount T := by
  unfold criticalZeroCount
  calc
    Fintype.card (ZetaCriticalZeroUpToHeight T)
      = ∑ _s : ZetaCriticalZeroUpToHeight T, 1 := by simp
    _ ≤ ∑ s : ZetaCriticalZeroUpToHeight T,
        analyticOrderNatAt riemannZeta s.1 := by
          apply Finset.sum_le_sum
          intro s _
          exact zetaCriticalZero_multiplicity_pos s
    _ = _ := rfl

/-- The canonical fixed-fourth packet has no more coordinates than the
multiplicity-weighted critical zero count through height 2h. -/
theorem upperFourthWaveletPacket_card_le_count
    (Y shell : ℕ) :
    (upperFourthWaveletPacket Y shell).n ≤
      criticalZeroCount (2 * upperShellHeight Y shell) := by
  unfold upperFourthWaveletPacket zetaSinePacketUpToHeight
  dsimp
  exact
    criticalZeroCoordinateCard_le_count
      (2 * upperShellHeight Y shell)

/--
The same classical critical zero-count support already carried by the reduced
WA07 capstone supplies the H4 packet-count law.
-/
theorem criticalZeroSupport_to_highShellPacketCount
    (Z : CriticalZeroCountSupport) :
    CriticalHighShellPacketCountLaw := by
  have hlog :
      Tendsto
        (fun Y : ℕ => Real.log ((Y : ℝ) + 2))
        atTop atTop := by
    exact Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ)
        tendsto_natCast_atTop_atTop)
  have hev :
      ∀ᶠ Y : ℕ in atTop,
        max (2 : ℝ) (Z.threshold : ℝ) ≤
          Real.log ((Y : ℝ) + 2) :=
    hlog.eventually
      (eventually_ge_atTop (max (2 : ℝ) (Z.threshold : ℝ)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  refine ⟨4 * Z.Ccount, by positivity, max N₀ 1, ?_⟩
  intro Y shell hY _hActive
  have hY₀ : N₀ ≤ Y := (le_max_left N₀ 1).trans hY
  have hY1 : 1 ≤ Y := (le_max_right N₀ 1).trans hY
  have hbase := hN₀ Y hY₀
  let h : ℝ := upperShellHeight Y shell
  have hlog2 : (2 : ℝ) ≤ Real.log ((Y : ℝ) + 2) :=
    (le_max_left _ _).trans hbase
  have hlogZ : (Z.threshold : ℝ) ≤ Real.log ((Y : ℝ) + 2) :=
    (le_max_right _ _).trans hbase
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ shell :=
    one_le_pow₀ (by norm_num)
  have hlogpos : 0 < Real.log ((Y : ℝ) + 2) := by linarith
  have hhlog :
      Real.log ((Y : ℝ) + 2) ≤ h := by
    dsimp [h, upperShellHeight, upperBlockY]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) hlogpos.le]
  have hh2 : (2 : ℝ) ≤ h := hlog2.trans hhlog
  have hthreshold :
      (Z.threshold : ℝ) ≤ 2 * h := by
    linarith
  have hcardNat :=
    upperFourthWaveletPacket_card_le_count Y shell
  have hcard :
      ((upperFourthWaveletPacket Y shell).n : ℝ) ≤
        (criticalZeroCount (2 * h) : ℝ) := by
    exact_mod_cast hcardNat
  have hcount := Z.count_upper (2 * h) hthreshold
  have h2hpos : 0 < 2 * h := by positivity
  have h2phpos : 0 < 2 + h := by positivity
  have h2h_one : (1 : ℝ) ≤ 2 * h := by linarith
  have h2ph_one : (1 : ℝ) ≤ 2 + h := by linarith
  have hquad :
      2 * h ≤ (2 + h) ^ 2 := by
    nlinarith [sq_nonneg h]
  have hlogcomp :
      Real.log (2 * h) ≤
        2 * Real.log (2 + h) := by
    have hhlog' := Real.log_le_log h2hpos hquad
    rw [Real.log_pow] at hhlog'
    norm_num at hhlog'
    exact hhlog'
  have habs2h :
      |Real.log (2 * h)| = Real.log (2 * h) :=
    abs_of_nonneg (Real.log_nonneg h2h_one)
  have habs2ph :
      |Real.log (2 + h)| = Real.log (2 + h) :=
    abs_of_nonneg (Real.log_nonneg h2ph_one)
  let L : ℝ := upperFourthLogWeight Y shell
  have hL :
      L = 1 + Real.log (2 + h) := by
    dsimp [L, upperFourthLogWeight, h]
    rw [habs2ph]
  have hlogweight :
      1 + |Real.log (2 * h)| ≤ 2 * L := by
    rw [habs2h, hL]
    linarith
  have hC : 0 ≤ Z.Ccount := Z.Ccount_nonneg
  have hh : 0 ≤ h := by linarith
  have hLnon : 0 ≤ L := by
    rw [hL]
    positivity
  calc
    ((upperFourthWaveletPacket Y shell).n : ℝ)
      ≤ (criticalZeroCount (2 * h) : ℝ) := hcard
    _ ≤ Z.Ccount * (2 * h) *
        (1 + |Real.log (2 * h)|) := hcount
    _ ≤ Z.Ccount * (2 * h) * (2 * L) := by
          exact mul_le_mul_of_nonneg_left hlogweight
            (mul_nonneg hC (mul_nonneg (by norm_num) hh))
    _ = 4 * Z.Ccount * h * L := by ring
    _ ≤ 4 * Z.Ccount * (1 + h) * L := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith)
              (mul_nonneg (by norm_num) hC))
            hLnon
    _ = 4 * Z.Ccount *
        (1 + upperShellHeight Y shell) *
          upperFourthLogWeight Y shell := by
          rfl

/-- Classical zero-count support directly supplies the H4 square-mass law. -/
theorem criticalZeroSupport_to_highShellSquareMass
    (Z : CriticalZeroCountSupport) :
    CriticalHighShellSquareMassLaw :=
  packetCount_to_squareMass
    (criticalZeroSupport_to_highShellPacketCount Z)

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
