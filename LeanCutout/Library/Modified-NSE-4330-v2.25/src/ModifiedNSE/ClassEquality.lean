import ModifiedNSE.CriticalCoverage
import ModifiedNSE.HighModes
import QuasiFeffermanB.CaloricFrequencyGeometry

/-! Viscosity-dependent coverage and the remaining fixed-viscosity multiplier test. -/

set_option autoImplicit false

namespace ModifiedNSE.NativeCoverage
noncomputable section
open SingularClosure QuasiFeffermanB MethbokeAddon.WeakFouriermanB
open scoped ENNReal BigOperators

/-- Squared amplitude of an initial component with lattice multiplier |k|^(1/2).
The zero mode is omitted. -/
def latticeHalfTerm (a : Field) (ki : FourierIndex) : ℝ :=
  if ki.1 = 0 then 0 else
    Real.sqrt (galerkinFreqSq ki.1 : ℝ) * Complex.normSq (datumFourierCoeff a ki.1 ki.2)

private theorem half_term_eq (a : Field) (ki : FourierIndex) :
    physicalHalfEnergyTerm a ki = (2 * Real.pi) * latticeHalfTerm a ki := by
  by_cases hk : ki.1 = 0
  · simp only [physicalHalfEnergyTerm, latticeHalfTerm, if_pos hk, mul_zero]
  · simp only [physicalHalfEnergyTerm, latticeHalfTerm, if_neg hk,
      criticalFrequencyWeight_eq_two_pi_radius ki.1 hk, mul_assoc]

theorem latticeHalfTerm_summable (a : Field) (ha : SmoothSigmaZero a) :
    Summable (latticeHalfTerm a) := by
  have hs := physicalH1_halfEnergy_summable (physicalH1_of_smooth_periodic a ha.smooth ha.periodic)
  have hπ : (2 : ℝ) * Real.pi ≠ 0 := ne_of_gt (by positivity)
  apply (hs.mul_left ((2 : ℝ) * Real.pi)⁻¹).congr
  intro ki
  change (2 * Real.pi)⁻¹ * physicalHalfEnergyTerm a ki = latticeHalfTerm a ki
  rw [half_term_eq, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]

theorem halfEnergy_eq_lattice_sum (a : Field) (ha : SmoothSigmaZero a) :
    (physicalHalfEnergy a).toReal = (2 * Real.pi) * ∑' ki, latticeHalfTerm a ki := by
  rw [physicalHalfEnergy_toReal_eq_tsum]
  calc
    _ = ∑' ki, (2 * Real.pi) * latticeHalfTerm a ki := tsum_congr (half_term_eq a)
    _ = _ := (latticeHalfTerm_summable a ha).tsum_mul_left _

/-- A direct test on the ordinary initial Fourier coefficients. -/
theorem covered_of_lattice_sum_lt (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a)
    (hs : (∑' ki, latticeHalfTerm a ki) < ν ^ 2) :
    a ∈ fourierClass ν hν ∧ Native.Regular3 ν a := by
  have hf := physicalH1_halfEnergy_ne_top (physicalH1_of_smooth_periodic a ha.smooth ha.periodic)
  have hsmall : physicalHalfEnergy a < ENNReal.ofReal (2 * Real.pi * ν ^ 2) := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt hf, halfEnergy_eq_lattice_sum a ha]
    exact mul_lt_mul_of_pos_left hs (by positivity)
  exact ⟨mem_fourierClass_of_criticalHalfEnergy_lt ν hν a ha hsmall,
    regular3_of_criticalHalfEnergy_lt ν hν a ha hsmall⟩

/-- Sufficient viscosity threshold for a finite squared homogeneous half norm. -/
def viscosityForHalfEnergy (S : ℝ) : ℝ := Real.sqrt (S / (2 * Real.pi))

theorem critical_test_iff_viscosity_gt (a : Field) (ha : SmoothSigmaZero a)
    (ν : ℝ) (hν : 0 < ν) :
    physicalHalfEnergy a < ENNReal.ofReal (2 * Real.pi * ν ^ 2) ↔
      viscosityForHalfEnergy (physicalHalfEnergy a).toReal < ν := by
  have hf := physicalH1_halfEnergy_ne_top (physicalH1_of_smooth_periodic a ha.smooth ha.periodic)
  have hπ : 0 < 2 * Real.pi := by positivity
  have hn : 0 ≤ (physicalHalfEnergy a).toReal / (2 * Real.pi) :=
    div_nonneg ENNReal.toReal_nonneg hπ.le
  rw [ENNReal.lt_ofReal_iff_toReal_lt hf, viscosityForHalfEnergy,
    Real.sqrt_lt hn hν.le, div_lt_iff₀ hπ, mul_comm (ν ^ 2) (2 * Real.pi)]

/-- One common viscosity works for every datum with squared half norm at most S,
as soon as that viscosity exceeds the threshold for S. -/
theorem covered_of_halfEnergy_bound {S ν : ℝ} (hν : 0 < ν)
    (hlarge : viscosityForHalfEnergy S < ν) (a : Field) (ha : SmoothSigmaZero a)
    (hbound : (physicalHalfEnergy a).toReal ≤ S) :
    a ∈ fourierClass ν hν ∧ Native.Regular3 ν a := by
  have hmono : viscosityForHalfEnergy (physicalHalfEnergy a).toReal ≤ viscosityForHalfEnergy S :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hbound (by positivity : 0 ≤ 2 * Real.pi))
  have hs := (critical_test_iff_viscosity_gt a ha ν hν).mpr (hmono.trans_lt hlarge)
  exact ⟨mem_fourierClass_of_criticalHalfEnergy_lt ν hν a ha hs,
    regular3_of_criticalHalfEnergy_lt ν hν a ha hs⟩

/-- Allowing viscosity to depend on the datum gives exact equality of sets. -/
theorem iUnion_fourierClass_eq_smoothData :
    (⋃ v : {ν : ℝ // 0 < ν}, fourierClass v.val v.property) = smoothData := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset (fun v => fourierClass_subset_smoothData v.val v.property)
  · intro a ha
    let x := viscosityForHalfEnergy (physicalHalfEnergy a).toReal
    have hx : 0 ≤ x := Real.sqrt_nonneg _
    have hx1 : 0 < x + 1 := by linarith
    refine Set.mem_iUnion.mpr ⟨⟨x + 1, hx1⟩, ?_⟩
    exact (covered_of_halfEnergy_bound (S := (physicalHalfEnergy a).toReal) hx1
      (show x < x + 1 by linarith) a ha le_rfl).1

/-- At fixed viscosity, it suffices to control the high modes of the data
outside both proved inclusion tests. The multiplier threshold L is a squared
angular frequency and may be chosen arbitrarily. -/
theorem fourierClass_eq_iff_remaining_high (ν : ℝ) (hν : 0 < ν) (L : ℝ) (hL : 0 ≤ L) :
    fourierClass ν hν = smoothData ↔
      ∀ (a : Field) (ha : SmoothSigmaZero a),
        ENNReal.ofReal (2 * Real.pi * ν ^ 2) ≤ physicalHalfEnergy a →
        localGalerkinTime ν (physicalDissipation a) <
          QuasiFeffermanB.cutoff (criticalL2Representative a) ν →
        CoefficientCriterion.BoundedOn (HighModes.highModes L) (canonicalCoefficients ν hν a ha)
          (QuasiFeffermanB.cutoff (criticalL2Representative a) ν) := by
  constructor
  · intro heq a ha _ _
    have hm : a ∈ fourierClass ν hν := heq.symm ▸ (show a ∈ smoothData from ha)
    obtain ⟨_, hb⟩ := hm
    exact (HighModes.boundedOn_iff_high ν hν a ha L hL _).mp hb
  · intro hhigh
    apply Set.Subset.antisymm (fourierClass_subset_smoothData ν hν)
    intro a ha
    by_cases hs : physicalHalfEnergy a < ENNReal.ofReal (2 * Real.pi * ν ^ 2)
    · exact mem_fourierClass_of_criticalHalfEnergy_lt ν hν a ha hs
    · by_cases hfit : QuasiFeffermanB.cutoff (criticalL2Representative a) ν ≤
          localGalerkinTime ν (physicalDissipation a)
      · exact mem_fourierClass_of_cutoff_le ν (physicalDissipation a) hν
          (physical_dissipation_nonneg a) a ha le_rfl hfit
      · exact ⟨ha, (HighModes.boundedOn_iff_high ν hν a ha L hL _).mpr
          (hhigh a ha (le_of_not_gt hs) (lt_of_not_ge hfit))⟩

end
end ModifiedNSE.NativeCoverage
