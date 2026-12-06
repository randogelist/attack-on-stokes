import AttackOnYM.NSEObstruction
import QuasiFeffermanB.PhysicalFourierL2
import SingularClosure.PeriodicFourierInjective

/-! Canonical GP scales: remove the scale existence and smallness premises.
The fourth root is defined using two real square roots and a harmless
positive denominator on the finite initial segment. It agrees exactly
with the B-Tier formula on the divergent tail. Prepared source only. -/
set_option autoImplicit false
open MeasureTheory SingularClosure QuasiFeffermanB

namespace AttackOnYM
noncomputable section

/-- An obstructed smooth periodic datum is nonzero and has strictly
positive physical L² energy. This proof uses actual Fourier uniqueness. -/
theorem obstructed_inverseEnergyConstant_pos (d : ObstructedDatum) :
    0 < inverseEnergyConstant d := by
  have hv := critical_continuous_memLp_cube d.datum.val
    d.datum.property.smooth.continuous 2
  let F := physicalFourierSequence d.datum.val hv
  have hF : ‖F‖ ^ 2 = physicalEnergy d.datum.val :=
    physicalFourierSequence_norm_sq d.datum.val hv
  have hne : F ≠ 0 := by
    intro hz
    have hc : datumFourierCoeff d.datum.val = 0 := by
      funext k i
      have hk := congrArg (fun w : FourierVectorSequence => w (k, i)) hz
      change datumFourierCoeff d.datum.val k i = 0 at hk
      exact hk
    have hc0 : datumFourierCoeff (0 : Field) = 0 := by
      funext k i
      simp [datumFourierCoeff, datumFourierIntegrand]
    have hzero : d.datum.val = (0 : Field) :=
      datumFourierCoeff_injective_continuous_periodic
        d.datum.val 0 d.datum.property.smooth.continuous continuous_const
        d.datum.property.periodic (by intro x i; rfl) (hc.trans hc0.symm)
    apply d.no_global
    refine ⟨0, 0, ?_⟩
    rw [hzero]
    exact globalSmoothNSE_zero d.viscosity
  have hE : 0 < physicalEnergy d.datum.val := by
    rw [← hF]
    exact pow_pos (norm_pos_iff.mpr hne) 2
  unfold inverseEnergyConstant
  exact div_pos (pow_pos hE 2) (mul_pos (by norm_num) d.viscosity_pos)

/-- Positive-denominator extension of (C/D)^(1/4) in fixed units. -/
def gpTolerance (C D : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (C / max 1 D))

theorem gpTolerance_pos {C : ℝ} (hC : 0 < C) (D : ℝ) :
    0 < gpTolerance C D := by
  unfold gpTolerance
  exact Real.sqrt_pos.2 (Real.sqrt_pos.2
    (div_pos hC (zero_lt_one.trans_le (le_max_left 1 D))))

theorem gpTolerance_fourth {C : ℝ} (hC : 0 ≤ C) (D : ℝ) :
    (gpTolerance C D)^4 * max 1 D = C := by
  have hD : 0 < max (1 : ℝ) D := zero_lt_one.trans_le (le_max_left 1 D)
  have hdiv : 0 ≤ C / max 1 D := div_nonneg hC hD.le
  calc
    (gpTolerance C D)^4 * max 1 D =
        ((gpTolerance C D)^2)^2 * max 1 D := by ring
    _ = C := by
      unfold gpTolerance
      rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hdiv]
      exact div_mul_cancel₀ _ hD.ne'

theorem gpTolerance_small_of_divergence {C : ℝ} (hC : 0 < C)
    (D : ℕ → ℝ)
    (hD : ∀ R : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → R < D n) :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      gpTolerance C (D n) < δ := by
  intro δ hδ
  obtain ⟨N, hN⟩ := hD (C / δ^4)
  refine ⟨N, ?_⟩
  intro n hn
  have hb : C < max 1 (D n) * δ^4 :=
    (div_lt_iff₀ (pow_pos hδ 4)).mp ((hN n hn).trans_le (le_max_right 1 (D n)))
  by_contra hbad
  have hp := pow_le_pow_left₀ hδ.le (le_of_not_gt hbad) 4
  have hm := mul_le_mul_of_nonneg_right hp
    (zero_le_one.trans (le_max_left 1 (D n)))
  have he := gpTolerance_fourth hC.le (D n)
  nlinarith only [hb, hm, he]

def canonicalGPTolerance {d : ObstructedDatum}
    (W : FouriermanWitness d) (a0 : ℝ) (n : ℕ) : ℝ :=
  gpTolerance (inverseEnergyConstant d * a0) (canonicalAction d W.horizon n)

def canonicalGPScale {d : ObstructedDatum}
    (W : FouriermanWitness d) (a0 : ℝ) (n : ℕ) : ℝ :=
  a0 / (canonicalGPTolerance W a0 n)^2

theorem canonicalGPTolerance_pos {d : ObstructedDatum}
    (W : FouriermanWitness d) {a0 : ℝ} (ha0 : 0 < a0) (n : ℕ) :
    0 < canonicalGPTolerance W a0 n :=
  gpTolerance_pos (mul_pos (obstructed_inverseEnergyConstant_pos d) ha0) _

theorem canonicalGPScale_pos {d : ObstructedDatum}
    (W : FouriermanWitness d) {a0 : ℝ} (ha0 : 0 < a0) (n : ℕ) :
    0 < canonicalGPScale W a0 n :=
  div_pos ha0 (pow_pos (canonicalGPTolerance_pos W ha0 n) 2)

theorem canonicalGPTolerance_small {d : ObstructedDatum}
    (W : FouriermanWitness d) {a0 : ℝ} (ha0 : 0 < a0) :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      canonicalGPTolerance W a0 n < δ :=
  gpTolerance_small_of_divergence
    (mul_pos (obstructed_inverseEnergyConstant_pos d) ha0)
    (canonicalAction d W.horizon) W.action_diverges

theorem canonicalGPScale_match {d : ObstructedDatum}
    (W : FouriermanWitness d) {a0 : ℝ} (ha0 : 0 < a0) (n : ℕ) :
    canonicalGPScale W a0 n * (canonicalGPTolerance W a0 n)^2 = a0 := by
  unfold canonicalGPScale
  exact div_mul_cancel₀ _ (pow_pos (canonicalGPTolerance_pos W ha0 n) 2).ne'

theorem canonicalGPAction_match_eventually {d : ObstructedDatum}
    (W : FouriermanWitness d) {a0 : ℝ} (ha0 : 0 < a0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (canonicalGPTolerance W a0 n)^4 * canonicalAction d W.horizon n =
        inverseEnergyConstant d * a0 := by
  obtain ⟨N, hN⟩ := W.action_diverges 1
  refine ⟨N, ?_⟩
  intro n hn
  have h := gpTolerance_fourth
    (mul_pos (obstructed_inverseEnergyConstant_pos d) ha0).le
    (canonicalAction d W.horizon n)
  rw [max_eq_right (hN n hn).le] at h
  exact h

end
end AttackOnYM
