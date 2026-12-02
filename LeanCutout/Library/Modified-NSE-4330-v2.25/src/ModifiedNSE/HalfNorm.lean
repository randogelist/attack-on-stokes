import ModifiedNSE.NativeAssembly
import QuasiFeffermanB.CaloricFrequencyGeometry
import QuasiFeffermanB.FourierEnergy

/-! The critical half-order norm in the two periodic formulations. -/

set_option autoImplicit false

open SingularClosure QuasiFeffermanB MethbokeAddon.WeakFouriermanB
open scoped BigOperators ENNReal

namespace ModifiedNSE.NativeAssembly
noncomputable section

private theorem halfTerm_eq (a : Field) (k : Frequency) :
    CInfSmall.sobolevTerm (1 / 2) (onTorus a) k =
      ∑ i : Fin 3, physicalHalfEnergyTerm a (k, i) := by
  classical
  by_cases hk : k = 0
  · simp [CInfSmall.sobolevTerm, physicalHalfEnergyTerm, hk]
  · have hfreq : CInfSmall.frequency k = criticalFrequencyWeight k := by
      rw [criticalFrequencyWeight_eq_two_pi_radius k hk]
      unfold CInfSmall.frequency galerkinFreqSq
      push_cast <;> rfl
    have hexponent : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    simp only [CInfSmall.sobolevTerm, if_neg hk, hfreq, hexponent, Real.rpow_one,
      onTorus_fourierCoeff, physicalHalfEnergyTerm, ← Complex.normSq_eq_norm_sq, ← Finset.mul_sum]

/-- The quotient-torus critical Fourier series converges for each native smooth
datum. Its value can therefore be used in a smallness test. -/
theorem criticalTerms_summable (a : Field) (ha : SmoothSigmaZero a) :
    Summable (CInfSmall.sobolevTerm (1 / 2) (onTorus a)) := by
  have hs := physicalH1_halfEnergy_summable (physicalH1_of_smooth_periodic a ha.smooth ha.periodic)
  have hi (i : Fin 3) : Summable (fun k : Frequency => physicalHalfEnergyTerm a (k, i)) :=
    hs.comp_injective (fun _ _ h => congrArg Prod.fst h)
  have hsum : Summable (fun k : Frequency => ∑ i : Fin 3, physicalHalfEnergyTerm a (k, i)) :=
    summable_sum (fun i _ => hi i)
  exact hsum.congr (fun k => (halfTerm_eq a k).symm)

/-- Equality with the native, extended-valued physical energy, after establishing
its finiteness on this datum. -/
theorem criticalNorm_sq_eq_halfEnergy (a : Field) (ha : SmoothSigmaZero a) :
    CInfSmall.criticalNorm (onTorus a) ^ 2 = (physicalHalfEnergy a).toReal := by
  have hs := physicalH1_halfEnergy_summable (physicalH1_of_smooth_periodic a ha.smooth ha.periodic)
  calc
    _ = ∑' k : Frequency, CInfSmall.sobolevTerm (1 / 2) (onTorus a) k :=
      CInfSmall.criticalNorm_sq_eq_tsum _
    _ = ∑' k : Frequency, ∑ i : Fin 3, physicalHalfEnergyTerm a (k, i) :=
      tsum_congr (halfTerm_eq a)
    _ = ∑' ki : FourierIndex, physicalHalfEnergyTerm a ki := by
      simpa only [tsum_fintype] using hs.tsum_prod.symm
    _ = _ := (physicalHalfEnergy_toReal_eq_tsum a).symm

/-- Literal equality of norms in the critical Sobolev space and in CInfSmall. -/
theorem criticalNorm_eq_native (a : Field) (ha : SmoothSigmaZero a) :
    CInfSmall.criticalNorm (onTorus a) =
      ‖physicalH1HalfDatum (physicalH1_of_smooth_periodic a ha.smooth ha.periodic)
        (smoothSigmaZero_fourier_meanZero ha)‖ := by
  have h := physicalH1HalfDatum_norm_sq
    (physicalH1_of_smooth_periodic a ha.smooth ha.periodic) (smoothSigmaZero_fourier_meanZero ha)
  calc
    _ = Real.sqrt (CInfSmall.criticalNorm (onTorus a) ^ 2) :=
      (Real.sqrt_sq (CInfSmall.criticalNorm_nonneg _)).symm
    _ = _ := by rw [criticalNorm_sq_eq_halfEnergy a ha, ← h, Real.sqrt_sq (norm_nonneg _)]

theorem mem_Knu_iff_native (ν C3 : ℝ) (hC3 : 0 < C3)
    (a : Field) (ha : SmoothSigmaZero a) :
    onTorus a ∈ CInfSmall.Knu ν C3 ↔
      CInfSmall.SmoothDatum (onTorus a) ∧
      8 * C3 ^ 3 * ‖physicalH1HalfDatum (physicalH1_of_smooth_periodic a ha.smooth ha.periodic)
        (smoothSigmaZero_fourier_meanZero ha)‖ < ν := by
  rw [CInfSmall.mem_Knu_iff_mul hC3, criticalNorm_eq_native a ha]

end
end ModifiedNSE.NativeAssembly
