import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreDimensionBound_uncompiled
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
noncomputable section

open Filter Asymptotics
open scoped Topology

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
For every exponent a>1, the face-height times one logarithm is negligible
relative to T^a.
-/
theorem faceHeight_mul_logScale_div_rpow_tendsto_zero
    {a : ℝ} (ha : 1 < a) :
    Tendsto
      (fun H : ℕ =>
        faceHeight H * faceLogScale H /
          Real.rpow (faceHeight H) a)
      atTop (𝓝 0) := by
  let d : ℝ := a - 1
  have hd : 0 < d := by
    dsimp [d]
    linarith
  have hInv :
      Tendsto
        (fun H : ℕ =>
          Real.rpow (faceHeight H) (-d))
        atTop (𝓝 0) :=
    (Real.tendsto_rpow_neg_atTop hd).comp faceHeight_tendsto_atTop
  have hLog :
      Tendsto
        (fun H : ℕ =>
          Real.log (faceHeight H) /
            Real.rpow (faceHeight H) d)
        atTop (𝓝 0) :=
    (Real.isLittleO_log_rpow_atTop hd).tendsto_div_nhds_zero.comp
      faceHeight_tendsto_atTop
  have hSum :
      Tendsto
        (fun H : ℕ =>
          Real.rpow (faceHeight H) (-d) +
            Real.log (faceHeight H) /
              Real.rpow (faceHeight H) d)
        atTop (𝓝 0) :=
    hInv.add hLog
  refine hSum.congr' ?_
  filter_upwards with H
  have hT : 0 < faceHeight H := faceHeight_pos H
  have hTd : 0 < Real.rpow (faceHeight H) d :=
    Real.rpow_pos_of_pos hT _
  have hTa : 0 < Real.rpow (faceHeight H) a :=
    Real.rpow_pos_of_pos hT _
  rw [faceLogScale_eq_one_add_log]
  have hpow :
      Real.rpow (faceHeight H) a =
        faceHeight H * Real.rpow (faceHeight H) d := by
    rw [show a = 1 + d by dsimp [d]; ring]
    rw [Real.rpow_add hT.le, Real.rpow_one]
  rw [hpow]
  have hneg :
      Real.rpow (faceHeight H) (-d) =
        1 / Real.rpow (faceHeight H) d := by
    rw [Real.rpow_neg hT.le]
    rfl
  rw [hneg]
  field_simp [hT.ne', hTd.ne', hTa.ne']
  ring

/-- Smaller real powers are negligible relative to a larger face power. -/
theorem faceHeight_rpow_div_rpow_tendsto_zero
    {a b : ℝ} (hab : b < a) :
    Tendsto
      (fun H : ℕ =>
        Real.rpow (faceHeight H) b /
          Real.rpow (faceHeight H) a)
      atTop (𝓝 0) := by
  let d : ℝ := a - b
  have hd : 0 < d := by
    dsimp [d]
    linarith
  have h :=
    (Real.tendsto_rpow_neg_atTop hd).comp faceHeight_tendsto_atTop
  refine h.congr' ?_
  filter_upwards with H
  have hT : 0 < faceHeight H := faceHeight_pos H
  rw [show b = a - d by dsimp [d]; ring]
  rw [Real.rpow_sub hT.le]
  rw [Real.rpow_neg hT.le]
  field_simp [Real.rpow_pos_of_pos hT a |>.ne',
    Real.rpow_pos_of_pos hT d |>.ne']
  ring

/-- Every fixed constant is negligible relative to a positive face power. -/
theorem const_div_faceHeight_rpow_tendsto_zero
    (A : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto
      (fun H : ℕ =>
        A / Real.rpow (faceHeight H) a)
      atTop (𝓝 0) := by
  have hinv :
      Tendsto
        (fun H : ℕ =>
          Real.rpow (faceHeight H) (-a))
        atTop (𝓝 0) :=
    (Real.tendsto_rpow_neg_atTop ha).comp faceHeight_tendsto_atTop
  have hmul := tendsto_const_nhds.mul hinv
  refine hmul.congr' ?_
  filter_upwards with H
  have hT : 0 < faceHeight H := faceHeight_pos H
  rw [Real.rpow_neg hT.le]
  rfl

/--
Fixed entropy, small-divisor and constant costs are eventually a strict
fraction of the available critical face exponent.

This is the scalar domination used by the Chen localization receiver.
-/
theorem faceCriticalExponentAbsorption
    (M A : ℝ)
    {a b : ℝ}
    (hM : 0 ≤ M)
    (ha : 1 < a)
    (hab : b < a) :
    ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      M * faceHeight H * faceLogScale H +
          Real.rpow (faceHeight H) b + A
        ≤
      (1 / 2 : ℝ) * Real.rpow (faceHeight H) a := by
  have h1 :=
    (faceHeight_mul_logScale_div_rpow_tendsto_zero ha).const_mul M
  have h2 := faceHeight_rpow_div_rpow_tendsto_zero hab
  have h3 := const_div_faceHeight_rpow_tendsto_zero A (by linarith)
  have hsum :
      Tendsto
        (fun H : ℕ =>
          M * (faceHeight H * faceLogScale H /
            Real.rpow (faceHeight H) a) +
          Real.rpow (faceHeight H) b /
            Real.rpow (faceHeight H) a +
          A / Real.rpow (faceHeight H) a)
        atTop (𝓝 0) := by
    simpa [add_assoc] using (h1.add h2).add h3
  have hev :
      ∀ᶠ H : ℕ in atTop,
        M * (faceHeight H * faceLogScale H /
          Real.rpow (faceHeight H) a) +
        Real.rpow (faceHeight H) b /
          Real.rpow (faceHeight H) a +
        A / Real.rpow (faceHeight H) a
          < (1 / 2 : ℝ) :=
    hsum.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, ?_⟩
  intro H hH
  have hh := hN H hH
  have hT : 0 < faceHeight H := faceHeight_pos H
  have hpow : 0 < Real.rpow (faceHeight H) a :=
    Real.rpow_pos_of_pos hT _
  have hmul := mul_lt_mul_of_pos_right hh hpow
  have heq :
      (M * (faceHeight H * faceLogScale H /
          Real.rpow (faceHeight H) a) +
        Real.rpow (faceHeight H) b /
          Real.rpow (faceHeight H) a +
        A / Real.rpow (faceHeight H) a) *
          Real.rpow (faceHeight H) a
        =
      M * faceHeight H * faceLogScale H +
        Real.rpow (faceHeight H) b + A := by
    field_simp [hpow.ne']
    ring
  rw [heq] at hmul
  exact hmul.le

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
