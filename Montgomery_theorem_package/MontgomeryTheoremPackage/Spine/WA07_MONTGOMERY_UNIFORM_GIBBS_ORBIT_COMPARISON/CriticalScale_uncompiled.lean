import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualZetaPackets_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

theorem faceTimeExponent_gt_one (slack : ℕ) :
    1 < faceTimeExponent slack := by
  unfold faceTimeExponent
  have h : 0 < (1 : ℝ) / ((slack : ℝ) + 1) := by
    positivity
  linarith

/-- Larger slack weakens the critical-time exponent monotonically. -/
theorem faceTimeExponent_antitone :
    Antitone faceTimeExponent := by
  intro a b hab
  unfold faceTimeExponent
  have ha : 0 < (a : ℝ) + 1 := by positivity
  have habr : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hab 1
  have hinv :
      (1 : ℝ) / ((b : ℝ) + 1) ≤
        1 / ((a : ℝ) + 1) :=
    one_div_le_one_div_of_le ha habr
  linarith

theorem faceTimeExponent_tendsto_one :
    Tendsto (fun slack : ℕ => faceTimeExponent slack)
      atTop (𝓝 (1 : ℝ)) := by
  have h :
      Tendsto (fun slack : ℕ => (1 : ℝ) / ((slack : ℝ) + 1))
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [faceTimeExponent] using
    (tendsto_const_nhds.add h :
      Tendsto
        (fun slack : ℕ => (1 : ℝ) +
          (1 : ℝ) / ((slack : ℝ) + 1))
        atTop (𝓝 ((1 : ℝ) + 0)))

theorem exists_faceTimeExponent_lt_one_add
    {η : ℝ} (hη : 0 < η) :
    ∃ slack : ℕ, faceTimeExponent slack < 1 + η := by
  have hev :
      ∀ᶠ slack : ℕ in atTop,
        faceTimeExponent slack < 1 + η :=
    faceTimeExponent_tendsto_one.eventually
      (lt_mem_nhds (by linarith : (1 : ℝ) < 1 + η))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact ⟨N, hN N le_rfl⟩

@[simp] theorem log_faceBlockY (slack H : ℕ) :
    Real.log (faceBlockY slack H) =
      Real.rpow (faceHeight H) (faceTimeExponent slack) := by
  simp [faceBlockY]

/-- Exact double-log conversion for the canonical positive-face block. -/
theorem log_log_faceBlockY (slack H : ℕ) :
    Real.log (Real.log (faceBlockY slack H)) =
      faceTimeExponent slack * Real.log (faceHeight H) := by
  rw [log_faceBlockY]
  rw [Real.log_rpow (by
    dsimp [faceHeight]
    positivity)]

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
