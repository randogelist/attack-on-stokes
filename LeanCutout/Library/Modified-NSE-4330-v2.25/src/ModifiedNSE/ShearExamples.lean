import ModifiedNSE.ParallelRegularity
import QuasiFeffermanB.FourierEnergy
import SingularClosure.SobolevSmoothRealization

/-! Native cosine shears at every prescribed initial critical half-energy. -/

set_option autoImplicit false

namespace ModifiedNSE.ShearExamples
noncomputable section

open SingularClosure QuasiFeffermanB MethbokeAddon.WeakFouriermanB
open scoped BigOperators ENNReal

def wave : Frequency := fun i => if i = 1 then 1 else 0

private theorem wave_ne_zero : wave ≠ 0 := by
  intro h
  have h1 := congrFun h (1 : Fin 3)
  norm_num [wave] at h1

private theorem wave_ne_neg : wave ≠ -wave := by
  intro h
  have h1 := congrFun h (1 : Fin 3)
  norm_num [wave] at h1

private theorem supported_plane {k : Frequency} (hk : k = wave ∨ k = -wave) :
    k 0 = 0 := by
  rcases hk with rfl | rfl <;> norm_num [wave]

def coefficients (A : ℝ) : FourierCoeff := fun k i =>
  if (k = wave ∨ k = -wave) ∧ i = 0 then ((A / 2 : ℝ) : ℂ) else 0

private theorem rapid (A : ℝ) (i : Fin 3) : RapidScalarFourier (fun k => coefficients A k i) := by
  intro m
  apply summable_of_ne_finset_zero (s := {wave, -wave})
  intro k hk
  have hout : ¬ (k = wave ∨ k = -wave) := by simpa using hk
  simp [coefficients, hout]

private theorem reality (A : ℝ) : SpectralReality (coefficients A) := by
  intro k i
  have hneg : (-k = wave ∨ -k = -wave) ↔ (k = wave ∨ k = -wave) := by
    simpa only [neg_eq_iff_eq_neg, neg_neg] using
      (or_comm : (k = -wave ∨ k = wave) ↔ (k = wave ∨ k = -wave))
  have hneg' : ((-k = wave ∨ -k = -wave) ∧ i = 0) ↔
      ((k = wave ∨ k = -wave) ∧ i = 0) :=
    ⟨fun h => ⟨hneg.mp h.1, h.2⟩, fun h => ⟨hneg.mpr h.1, h.2⟩⟩
  by_cases h : (k = wave ∨ k = -wave) ∧ i = 0
  · simp only [coefficients, if_pos h, if_pos (hneg'.mpr h), Complex.star_def, Complex.conj_ofReal]
  · simp only [coefficients, if_neg h, if_neg (fun h' => h (hneg'.mp h')), star_zero]

private theorem meanZero (A : ℝ) : SpectralMeanZero (coefficients A) := by
  intro i
  have hn : (0 : Frequency) ≠ -wave := fun h => wave_ne_zero (neg_eq_zero.mp h.symm)
  simp [coefficients, Ne.symm wave_ne_zero, hn]

private theorem solenoidal (A : ℝ) : SpectralSolenoidal (coefficients A) := by
  intro k
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : (k = wave ∨ k = -wave) ∧ i = 0
  · obtain ⟨hk, rfl⟩ := h
    simp [supported_plane hk]
  · simp [coefficients, h]

def datum (A : ℝ) : Field := smoothFourierSynthesis (coefficients A)

theorem datum_smooth (A : ℝ) : SmoothSigmaZero (datum A) :=
  ⟨smoothFourierSynthesis_contDiff _ (rapid A), smoothFourierSynthesis_periodic _,
    smoothFourierSynthesis_divergence_free _ (rapid A) (solenoidal A),
    smoothFourierSynthesis_meanZero _ (rapid A) (meanZero A)⟩

theorem datum_coefficients (A : ℝ) : datumFourierCoeff (datum A) = coefficients A :=
  datumFourierCoeff_smoothFourierSynthesis _ (rapid A) (reality A)

/-- In physical coordinates the velocity points in coordinate zero and
oscillates in coordinate one. -/
theorem datum_apply (A : ℝ) (x : Vec) (i : Fin 3) :
    datum A x i = if i = 0 then A * Real.cos (2 * Real.pi * x 1) else 0 := by
  change (∑' k : Frequency, fourierCharacter k x * coefficients A k i).re = _
  have hsum : (∑' k : Frequency, fourierCharacter k x * coefficients A k i) =
      ∑ k ∈ ({wave, -wave} : Finset Frequency), fourierCharacter k x * coefficients A k i := by
    apply tsum_eq_sum
    intro k hk
    have hout : ¬ (k = wave ∨ k = -wave) := by simpa using hk
    simp [coefficients, hout]
  rw [hsum, Finset.sum_pair wave_ne_neg, fourierCharacter_neg]
  by_cases hi : i = 0
  · rw [if_pos hi]
    subst i
    have hdot : (∑ j : Fin 3, (wave j : ℝ) * x j) = x 1 := by
      norm_num [wave, Fin.sum_univ_three]
    have hre : (fourierCharacter wave x).re = Real.cos (2 * Real.pi * x 1) := by
      rw [fourierCharacter, hdot, Complex.exp_ofReal_mul_I_re]
    have hp : coefficients A wave 0 = ((A / 2 : ℝ) : ℂ) := if_pos ⟨Or.inl rfl, rfl⟩
    have hm : coefficients A (-wave) 0 = ((A / 2 : ℝ) : ℂ) := if_pos ⟨Or.inr rfl, rfl⟩
    simp only [hp, hm, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.star_def, Complex.conj_re, hre]
    ring
  · simp [coefficients, hi]

theorem datum_parallel (A : ℝ) : ParallelCoverage.ParallelData (datum A) := by
  apply ParallelCoverage.parallelData_of_coordinate (datum A) 0
  · intro k j hj
    rw [datum_coefficients]
    simp [coefficients, hj]
  · intro k hk
    rw [datum_coefficients]
    have hout : ¬ (k = wave ∨ k = -wave) := fun h => hk (supported_plane h)
    simp [coefficients, hout]

private theorem weight_wave : criticalFrequencyWeight wave = 2 * Real.pi := by
  have hs : galerkinFreqSq wave = 1 := by norm_num [galerkinFreqSq, wave, Fin.sum_univ_three]
  rw [criticalFrequencyWeight, if_neg wave_ne_zero, laplacianFrequency, hs,
    Int.cast_one, mul_one, Real.sqrt_sq (by positivity)]

theorem halfEnergy_toReal (A : ℝ) : (physicalHalfEnergy (datum A)).toReal = Real.pi * A ^ 2 := by
  have active (k : Frequency) (hk : k = wave ∨ k = -wave) (h0 : k ≠ 0) :
      physicalHalfEnergyTerm (datum A) (k, 0) = criticalFrequencyWeight k * (A / 2) ^ 2 := by
    change (if k = 0 then 0 else criticalFrequencyWeight k *
      Complex.normSq (datumFourierCoeff (datum A) k 0)) = _
    rw [if_neg h0, datum_coefficients, coefficients, if_pos (And.intro hk rfl),
      Complex.normSq_ofReal, pow_two (A / 2)]
  have hne : (wave, (0 : Fin 3)) ≠ (-wave, 0) :=
    fun h => wave_ne_neg (congrArg Prod.fst h)
  have hout : ∀ ki ∉ ({(wave, 0), (-wave, 0)} : Finset FourierIndex),
      physicalHalfEnergyTerm (datum A) ki = 0 := by
    rintro ⟨k, i⟩ hki
    have h : ¬ ((k = wave ∨ k = -wave) ∧ i = 0) := by
      rintro ⟨hk, rfl⟩
      rcases hk with rfl | rfl <;> exact hki (by simp)
    simp [physicalHalfEnergyTerm, datum_coefficients, coefficients, h]
  rw [physicalHalfEnergy_toReal_eq_tsum, tsum_eq_sum hout, Finset.sum_pair hne,
    active wave (Or.inl rfl) wave_ne_zero,
    active (-wave) (Or.inr rfl) (neg_ne_zero.mpr wave_ne_zero),
    criticalFrequencyWeight_neg, weight_wave]
  ring

theorem halfEnergy (A : ℝ) : physicalHalfEnergy (datum A) = ENNReal.ofReal (Real.pi * A ^ 2) := by
  have ha := datum_smooth A
  have hf := physicalH1_halfEnergy_ne_top
    (physicalH1_of_smooth_periodic (datum A) ha.smooth ha.periodic)
  exact (ENNReal.ofReal_toReal hf).symm.trans (congrArg ENNReal.ofReal (halfEnergy_toReal A))

theorem covered (ν : ℝ) (hν : 0 < ν) (A : ℝ) :
    datum A ∈ NativeCoverage.fourierClass ν hν ∧ Native.Regular3 ν (datum A) :=
  ⟨ParallelCoverage.mem_fourierClass ν hν _ (datum_smooth A) (datum_parallel A),
    ParallelCoverage.regular3_of_parallel ν hν _ (datum_smooth A) (datum_parallel A)⟩

/-- At each fixed positive viscosity these covered data realize every finite
nonnegative value of the initial squared critical norm. -/
theorem exists_covered_with_halfEnergy (ν : ℝ) (hν : 0 < ν) (S : ℝ) (hS : 0 ≤ S) :
    ∃ a : Field, SmoothSigmaZero a ∧ physicalHalfEnergy a = ENNReal.ofReal S ∧
      a ∈ NativeCoverage.fourierClass ν hν ∧ Native.Regular3 ν a := by
  let A := Real.sqrt (S / Real.pi)
  have hA : A ^ 2 = S / Real.pi := Real.sq_sqrt (div_nonneg hS Real.pi_pos.le)
  have henergy : physicalHalfEnergy (datum A) = ENNReal.ofReal S := by
    rw [halfEnergy, hA, ← mul_div_assoc, mul_div_cancel_left₀ S Real.pi_pos.ne']
  exact ⟨datum A, datum_smooth A, henergy, covered ν hν A⟩

/-- Even one of the two active Fourier components bounds the physical
energy from below. -/
theorem energy_lower (A : ℝ) : (A / 2) ^ 2 ≤ physicalEnergy (datum A) := by
  have ha := datum_smooth A
  have hB := (physicalH1_cutoff_bounds
    (physicalH1_of_smooth_periodic (datum A) ha.smooth ha.periodic) 1).1
  rw [datum_coefficients] at hB
  have hw : wave ∈ cutoffModes 1 := by
    apply (mem_cutoffModes_iff 1 wave).mpr
    refine ⟨?_, wave_ne_zero, ?_⟩
    · intro i
      by_cases hi : i = 1 <;> norm_num [wave, hi]
    · norm_num [galerkinFreqSq, wave, Fin.sum_univ_three]
  have hp : coefficients A wave 0 = ((A / 2 : ℝ) : ℂ) := if_pos ⟨Or.inl rfl, rfl⟩
  calc
    (A / 2) ^ 2 = Complex.normSq (coefficients A wave 0) := by
      rw [hp, Complex.normSq_ofReal, pow_two]
    _ ≤ ∑ i : Fin 3, Complex.normSq (coefficients A wave i) :=
      Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (coefficients A wave i))
        (Finset.mem_univ 0)
    _ ≤ coefficientEnergy 1 (coefficients A) := by
      unfold coefficientEnergy
      exact Finset.single_le_sum
        (fun k _ => Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (coefficients A k i))) hw
    _ ≤ _ := hB

private theorem localTime_le_one (ν R : ℝ) (hν : 0 < ν) (hR : 0 ≤ R) :
    localGalerkinTime ν R ≤ 1 := by
  have hκ : 0 ≤ galerkinEnstrophyConstant / ν ^ 3 :=
    div_nonneg galerkinEnstrophyConstant_pos.le (pow_nonneg hν.le _)
  have hc : 1 ≤ 16 * (galerkinEnstrophyConstant / ν ^ 3 + 1) := by linarith only [hκ]
  have hr : 1 ≤ (R + 1) ^ 2 := by nlinarith only [hR, sq_nonneg R]
  unfold localGalerkinTime localCubicTime
  apply (div_le_iff₀ (mul_pos (zero_lt_one.trans_le hc) (zero_lt_one.trans_le hr))).mpr
  simpa only [one_mul] using mul_le_mul hc hr zero_le_one (zero_le_one.trans hc)

/-- The class contains a shear beyond both the small critical-energy test
and the explicit local Galerkin window test at each fixed viscosity. -/
theorem exists_covered_beyond_both_tests (ν : ℝ) (hν : 0 < ν) :
    ∃ A : ℝ, ENNReal.ofReal (2 * Real.pi * ν ^ 2) ≤ physicalHalfEnergy (datum A) ∧
      localGalerkinTime ν (physicalDissipation (datum A)) <
        cutoff (criticalL2Representative (datum A)) ν ∧
      datum A ∈ NativeCoverage.fourierClass ν hν ∧ Native.Regular3 ν (datum A) := by
  let D := 8 * Real.pi ^ 2 * ν ^ 5
  let B := max (2 * ν ^ 2) D + 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hDB : D < B := by dsimp [B]; linarith only [le_max_right (2 * ν ^ 2) D]
  have hνB : 2 * ν ^ 2 < B := by dsimp [B]; linarith only [le_max_left (2 * ν ^ 2) D]
  have hB : 1 ≤ B := by dsimp [B]; linarith only [sq_nonneg ν, le_max_left (2 * ν ^ 2) D]
  have hsq : B ≤ B ^ 2 := by nlinarith only [hB, sq_nonneg (B - 1)]
  have hE : B ≤ physicalEnergy (datum (2 * B)) := by
    apply hsq.trans
    simpa only [mul_div_cancel_left₀ B (by norm_num : (2 : ℝ) ≠ 0)] using energy_lower (2 * B)
  have hE1 : 1 ≤ physicalEnergy (datum (2 * B)) := hB.trans hE
  have hEsq : physicalEnergy (datum (2 * B)) ≤ physicalEnergy (datum (2 * B)) ^ 2 := by
    nlinarith only [hE1, sq_nonneg (physicalEnergy (datum (2 * B)) - 1)]
  have hcut : 1 < cutoff (criticalL2Representative (datum (2 * B))) ν := by
    rw [smooth_datum_cutoff (datum_smooth (2 * B)) ν]
    apply (lt_div_iff₀ hD).mpr
    rw [one_mul]
    exact hDB.trans_le (hE.trans hEsq)
  refine ⟨2 * B, ?_, (localTime_le_one ν _ hν (physical_dissipation_nonneg _)).trans_lt hcut,
    covered ν hν (2 * B)⟩
  rw [halfEnergy]
  apply ENNReal.ofReal_le_ofReal
  calc
    2 * Real.pi * ν ^ 2 = Real.pi * (2 * ν ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (show 2 * ν ^ 2 ≤ (2 * B) ^ 2 by nlinarith only [hνB, hsq, sq_nonneg B]) Real.pi_pos.le

end
end ModifiedNSE.ShearExamples
