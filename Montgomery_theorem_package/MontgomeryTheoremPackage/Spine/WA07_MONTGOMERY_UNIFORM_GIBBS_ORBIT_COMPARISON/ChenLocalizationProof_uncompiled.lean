import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreChenReceiver_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCriticalExponentAbsorption_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreDimensionBound_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceKroneckerElementary_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Fixed natural powers are bounded by the exponential entropy surrogate. -/
theorem natCast_pow_le_exp_mul
    {M D : ℕ} (hM : 1 ≤ M) :
    (M : ℝ) ^ D ≤ Real.exp ((M : ℝ) * (D : ℝ)) := by
  have hM0 : 0 ≤ (M : ℝ) := by positivity
  have hbase :
      (M : ℝ) ≤ Real.exp (M : ℝ) := by
    have h := Real.add_one_le_exp (M : ℝ)
    linarith
  have hp :
      (M : ℝ) ^ D ≤ (Real.exp (M : ℝ)) ^ D :=
    pow_le_pow_left₀ hM0 hbase D
  calc
    (M : ℝ) ^ D ≤ (Real.exp (M : ℝ)) ^ D := hp
    _ = Real.exp ((M : ℝ) * (D : ℝ)) := by
      rw [← Real.exp_nsmul]
      simp [nsmul_eq_mul, mul_comm]

/--
Once the face-core mass/entropy asymptotics are available, Chen's fixed-M
localization cost always fits inside the critical face block.

No extra zero-count theorem is needed here: FaceCoreAsymptotics already gives
the eventual exact-coordinate bound D <= T*L.
-/
theorem faceCoreAsymptotics_to_chenLocalizationFits
    (hAsym : FaceCoreAsymptotics) :
    ChenLocalizationFitsFaceBlock := by
  intro Z Cmass hCmass slack M hM Cgap hCgap ε hε
  let a : ℝ := faceTimeExponent slack
  let b : ℝ := 1 + faceELIEpsilon slack
  have ha : 1 < a := by
    dsimp [a]
    exact faceTimeExponent_gt_one slack
  have hab : b < a := by
    dsimp [a, b]
    exact faceSmallDivisorExponent_lt_timeExponent slack
  obtain ⟨Ndim, hDim⟩ :=
    faceCoreCoordinateCount_le_height_mul_logScale hAsym
  obtain ⟨Nexp, hExp⟩ :=
    faceCriticalExponentAbsorption (M : ℝ) 0
      (by positivity) ha hab
  let K : ℝ :=
    ((Real.pi ^ 3 / 2) * Cmass) / Cgap
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hTa :
      Tendsto
        (fun H : ℕ => Real.rpow (faceHeight H) a)
        atTop atTop :=
    (Real.tendsto_rpow_atTop (by linarith : 0 < a)).comp
      faceHeight_tendsto_atTop
  have hneg :
      Tendsto
        (fun H : ℕ =>
          -(1 / 2 : ℝ) * Real.rpow (faceHeight H) a)
        atTop atBot :=
    (tendsto_const_mul_atBot_of_neg
      (by norm_num : -(1 / 2 : ℝ) < 0)).2 hTa
  have hdecay :
      Tendsto
        (fun H : ℕ =>
          K * Real.exp
            (-(1 / 2 : ℝ) *
              Real.rpow (faceHeight H) a))
        atTop (𝓝 0) :=
    tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg)
  have hev :
      ∀ᶠ H : ℕ in atTop,
        K * Real.exp
            (-(1 / 2 : ℝ) *
              Real.rpow (faceHeight H) a)
          < ε / 4 :=
    hdecay.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))
  obtain ⟨Ndec, hDec⟩ := eventually_atTop.1 hev
  refine ⟨max Ndim (max Nexp Ndec), ?_⟩
  intro H hH
  have hdim := hDim H
    ((le_max_left Ndim _).trans hH)
  have hexp := hExp H
    ((le_max_left Nexp Ndec).trans
      ((le_max_right Ndim _).trans hH))
  have hdec := hDec H
    ((le_max_right Nexp Ndec).trans
      ((le_max_right Ndim _).trans hH))
  let D := criticalZeroCoordinateCount (faceCoreHeight H)
  let T := faceHeight H
  let L := faceLogScale H
  have hD :
      (D : ℝ) ≤ T * L := by
    simpa [D, T, L] using hdim
  have hMD :
      (M : ℝ) * (D : ℝ) ≤
        (M : ℝ) * T * L := by
    have hM0 : 0 ≤ (M : ℝ) := by positivity
    nlinarith
  have hpow :
      (M : ℝ) ^ D ≤
        Real.exp ((M : ℝ) * (D : ℝ)) :=
    natCast_pow_le_exp_mul hM
  have hcost :
      (M : ℝ) * (D : ℝ) +
          Real.rpow T b -
          Real.rpow T a
        ≤
      -(1 / 2 : ℝ) * Real.rpow T a := by
    have hx :
        (M : ℝ) * T * L +
            Real.rpow T b
          ≤
        (1 / 2 : ℝ) * Real.rpow T a := by
      simpa [T, L, a, b] using hexp
    nlinarith
  have hratio :
      (Real.pi ^ 3 / 2) * Cmass * ((M : ℝ) ^ D) /
          (faceBlockY slack H *
            (Cgap * Real.exp
              (-(Real.rpow T b))))
        ≤
      K * Real.exp
        ((M : ℝ) * (D : ℝ) +
          Real.rpow T b -
          Real.rpow T a) := by
    have hden :
        0 <
          faceBlockY slack H *
            (Cgap * Real.exp (-(Real.rpow T b))) := by
      positivity
    apply (div_le_div_iff₀ hden
      (by
        dsimp [K]
        positivity : 0 < Cgap * faceBlockY slack H *
          Real.exp (-(Real.rpow T b)))).2
    have hA :
        0 ≤ (Real.pi ^ 3 / 2) * Cmass := by positivity
    have hp' :
        (Real.pi ^ 3 / 2) * Cmass * ((M : ℝ) ^ D) ≤
          (Real.pi ^ 3 / 2) * Cmass *
            Real.exp ((M : ℝ) * (D : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow hA
    have hblock :
        faceBlockY slack H =
          Real.exp (Real.rpow T a) := by
      rfl
    rw [hblock]
    dsimp [K]
    rw [Real.exp_neg]
    have hCne : Cgap ≠ 0 := hCgap.ne'
    have hEa : Real.exp (Real.rpow T a) ≠ 0 := Real.exp_ne_zero _
    have hEb : Real.exp (Real.rpow T b) ≠ 0 := Real.exp_ne_zero _
    have hident :
        ((Real.pi ^ 3 / 2) * Cmass *
            Real.exp ((M : ℝ) * (D : ℝ))) /
            (Real.exp (Real.rpow T a) *
              (Cgap * (Real.exp (Real.rpow T b))⁻¹))
          =
        (((Real.pi ^ 3 / 2) * Cmass) / Cgap) *
          Real.exp
            ((M : ℝ) * (D : ℝ) +
              Real.rpow T b -
              Real.rpow T a) := by
      rw [Real.exp_add, Real.exp_sub]
      field_simp [hCne, hEa, hEb]
      ring
    exact hp'.trans_eq hident
  have hexpmono :
      K * Real.exp
          ((M : ℝ) * (D : ℝ) +
            Real.rpow T b -
            Real.rpow T a)
        ≤
      K * Real.exp
          (-(1 / 2 : ℝ) * Real.rpow T a) := by
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hcost) hK
  exact hratio.trans (hexpmono.trans hdec.le)

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
