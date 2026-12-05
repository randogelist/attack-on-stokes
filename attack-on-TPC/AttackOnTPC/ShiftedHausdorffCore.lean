import AttackOnTPC.HXYCore
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal
open AttackOnTPC.TraceReceiver

namespace AttackOnTPC.ShiftedHausdorff

/-! The literal probability measure with geometric atom masses at
1-1/n. The two unused indices 0 and 1 are placed at 1/2 and have mass 0.
The exact-readout premise is the input from the preceding trace spine.
No shifted correlation or RH axiom is introduced here. -/

def edgeNode (n : ℕ) : ℝ := 1 - 1 / ((max n 2 : ℕ) : ℝ)

theorem edgeNode_bounds (n : ℕ) :
    0 ≤ edgeNode n ∧ edgeNode n < 1 := by
  have hn : (2 : ℝ) ≤ ((max n 2 : ℕ) : ℝ) := by
    exact_mod_cast le_max_right n 2
  have hp : 0 < ((max n 2 : ℕ) : ℝ) := by linarith
  have hdiv : 1 / ((max n 2 : ℕ) : ℝ) ≤ 1 :=
    (div_le_iff₀ hp).2 (by linarith)
  have hpos : 0 < 1 / ((max n 2 : ℕ) : ℝ) := by positivity
  unfold edgeNode
  exact ⟨by linarith, by linarith⟩

theorem edgeNode_mono : Monotone edgeNode := by
  intro n m hnm
  have hn : (2 : ℝ) ≤ ((max n 2 : ℕ) : ℝ) := by
    exact_mod_cast le_max_right n 2
  have hnm' : ((max n 2 : ℕ) : ℝ) ≤ ((max m 2 : ℕ) : ℝ) := by
    exact_mod_cast max_le_max hnm (le_refl 2)
  have h := one_div_le_one_div_of_le (show 0 < ((max n 2 : ℕ) : ℝ) by linarith) hnm'
  unfold edgeNode
  linarith

def atomWeight (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ)^n * pairWeight A n

theorem weight_bounds (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (n : ℕ) : 0 ≤ atomWeight A n ∧ atomWeight A n ≤ (1 / 2 : ℝ)^n := by
  have hp := pairWeight_bounds A hA n
  have hw : 0 ≤ (1 / 2 : ℝ)^n := by positivity
  unfold atomWeight
  exact ⟨mul_nonneg hw hp.1,
    by simpa using mul_le_mul_of_nonneg_left hp.2 hw⟩

theorem weight_summable (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    Summable (atomWeight A) :=
  summable_geometric_two.of_nonneg_of_le
    (fun n => (weight_bounds A hA n).1)
    (fun n => (weight_bounds A hA n).2)

def normalizer (A : ℕ → ℝ) : ℝ := ∑' n : ℕ, atomWeight A n

theorem weight_of_twin (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    {n : ℕ} (ht : TwinAt n) :
    atomWeight A n = (1 / 2 : ℝ)^n := by
  classical
  unfold atomWeight
  rw [pairWeight_eq_gram A hA n]
  simp [gramDiagonal, ht]

theorem weight_of_not_twin (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    {n : ℕ} (ht : ¬ TwinAt n) : atomWeight A n = 0 := by
  classical
  unfold atomWeight
  rw [pairWeight_eq_gram A hA n]
  simp [gramDiagonal, ht]

theorem normalizer_pos (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    0 < normalizer A := by
  have ht : TwinAt 3 := by
    change Nat.Prime 3 ∧ Nat.Prime (3 + 2)
    decide
  have hpos : 0 < atomWeight A 3 := by
    rw [weight_of_twin A hA ht]
    positivity
  exact hpos.trans_le ((weight_summable A hA).le_tsum 3
    (fun n _ => (weight_bounds A hA n).1))

def atomMass (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  atomWeight A n / normalizer A

theorem mass_nonneg (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (n : ℕ) : 0 ≤ atomMass A n :=
  div_nonneg (weight_bounds A hA n).1 (normalizer_pos A hA).le

theorem mass_summable (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    Summable (atomMass A) := by
  unfold atomMass
  exact (weight_summable A hA).div_const _

theorem mass_sum_one (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    (∑' n : ℕ, atomMass A n) = 1 := by
  simp only [atomMass, tsum_div_const]
  change normalizer A / normalizer A = 1
  exact div_self (normalizer_pos A hA).ne'

theorem mass_pos_of_twin (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    {n : ℕ} (ht : TwinAt n) : 0 < atomMass A n := by
  unfold atomMass
  rw [weight_of_twin A hA ht]
  exact div_pos (by positivity) (normalizer_pos A hA)

def shiftedMeasure (A : ℕ → ℝ) : Measure ℝ :=
  Measure.sum (fun n : ℕ =>
    ENNReal.ofReal (atomMass A n) • Measure.dirac (edgeNode n))

theorem shiftedMeasure_probability (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) : IsProbabilityMeasure (shiftedMeasure A) := by
  constructor
  unfold shiftedMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (mass_nonneg A hA) (mass_summable A hA),
    mass_sum_one A hA, ENNReal.ofReal_one]

theorem shiftedMeasure_supported (A : ℕ → ℝ) :
    shiftedMeasure A (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  unfold shiftedMeasure
  apply (Measure.sum_apply_eq_zero' (measurableSet_Icc.compl)).2
  intro n
  have hn : edgeNode n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(edgeNode_bounds n).1, (edgeNode_bounds n).2.le⟩
  rw [Measure.smul_apply, Measure.dirac_apply]
  simp [Set.indicator, hn]

def moments (A : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' n : ℕ, atomMass A n * (edgeNode n)^k

theorem moments_integral (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (k : ℕ) :
    (∫ t : ℝ, t^k ∂(shiftedMeasure A)) = moments A k := by
  unfold shiftedMeasure moments
  rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  apply tsum_congr
  intro n
  rw [ENNReal.toReal_ofReal (mass_nonneg A hA n), smul_eq_mul]

theorem moment_summable (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (k : ℕ) :
    Summable (fun n : ℕ => atomMass A n * (edgeNode n)^k) := by
  apply (mass_summable A hA).of_nonneg_of_le
  · intro n
    exact mul_nonneg (mass_nonneg A hA n) (pow_nonneg (edgeNode_bounds n).1 _)
  · intro n
    have hp : edgeNode n ^ k ≤ (1 : ℝ)^k :=
      pow_le_pow_left₀ (edgeNode_bounds n).1 (edgeNode_bounds n).2.le _
    simpa using mul_le_mul_of_nonneg_left hp (mass_nonneg A hA n)

theorem moment_nonneg (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (k : ℕ) : 0 ≤ moments A k :=
  tsum_nonneg (fun n => mul_nonneg (mass_nonneg A hA n)
    (pow_nonneg (edgeNode_bounds n).1 _))

theorem moment_lower_atom (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (n k : ℕ) : atomMass A n * (edgeNode n)^k ≤ moments A k :=
  (moment_summable A hA k).le_tsum n
    (fun j _ => mul_nonneg (mass_nonneg A hA j)
      (pow_nonneg (edgeNode_bounds j).1 _))

theorem moment_upper_support (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (q : ℝ) (hq : 0 ≤ q)
    (hSupport : ∀ n : ℕ, atomMass A n ≠ 0 → edgeNode n ≤ q)
    (k : ℕ) : moments A k ≤ q^k := by
  have hsum : Summable (fun n : ℕ => atomMass A n * q^k) :=
    (mass_summable A hA).mul_right _
  calc
    moments A k ≤ ∑' n : ℕ, atomMass A n * q^k :=
      (moment_summable A hA k).tsum_le_tsum (fun n => by
        by_cases hz : atomMass A n = 0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (edgeNode_bounds n).1 (hSupport n hz) _)
            (mass_nonneg A hA n)) hsum
    _ = q^k := by rw [tsum_mul_right, mass_sum_one A hA, one_mul]

def rootMoment (A : ℕ → ℝ) (k : ℕ) : ℝ :=
  moments A k ^ ((k : ℝ)⁻¹)

def EdgeSaturation (A : ℕ → ℝ) : Prop :=
  Tendsto (rootMoment A) atTop (𝓝 1)

theorem rootMoment_le_one (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (k : ℕ) : rootMoment A k ≤ 1 := by
  have hm : moments A k ≤ 1 := by
    simpa using moment_upper_support A hA 1 zero_le_one
      (fun n _ => (edgeNode_bounds n).2.le) k
  unfold rootMoment
  simpa using Real.rpow_le_rpow (moment_nonneg A hA k) hm
    (inv_nonneg.mpr (Nat.cast_nonneg k))

theorem rootMoment_lower_atom (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (n : ℕ) {k : ℕ} (hk : k ≠ 0) :
    (atomMass A n)^((k : ℝ)⁻¹) * edgeNode n ≤ rootMoment A k := by
  have h := Real.rpow_le_rpow
    (mul_nonneg (mass_nonneg A hA n) (pow_nonneg (edgeNode_bounds n).1 _))
    (moment_lower_atom A hA n k)
    (inv_nonneg.mpr (Nat.cast_nonneg k))
  rw [Real.mul_rpow (mass_nonneg A hA n) (pow_nonneg (edgeNode_bounds n).1 _),
    Real.pow_rpow_inv_natCast (edgeNode_bounds n).1 hk] at h
  exact h

theorem rootMoment_upper_empty_tail (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) (R : ℕ)
    (hEmpty : ∀ n : ℕ, R ≤ n → ¬ TwinAt n)
    {k : ℕ} (hk : k ≠ 0) :
    rootMoment A k ≤ edgeNode R := by
  have hSupport : ∀ n : ℕ, atomMass A n ≠ 0 → edgeNode n ≤ edgeNode R := by
    intro n hn
    by_cases h : R ≤ n
    · exfalso
      apply hn
      simp [atomMass, weight_of_not_twin A hA (hEmpty n h)]
    · exact edgeNode_mono (by omega)
  have h := Real.rpow_le_rpow (moment_nonneg A hA k)
    (moment_upper_support A hA (edgeNode R) (edgeNode_bounds R).1 hSupport k)
    (inv_nonneg.mpr (Nat.cast_nonneg k))
  rw [Real.pow_rpow_inv_natCast (edgeNode_bounds R).1 hk] at h
  exact h

private theorem const_root_tendsto_one (a : ℝ) (ha : 0 < a) :
    Tendsto (fun k : ℕ => a ^ ((k : ℝ)⁻¹)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun k : ℕ => ((k : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc : ContinuousAt (fun x : ℝ => a^x) 0 :=
    Real.continuousAt_const_rpow ha.ne'
  simpa only [Function.comp_def, Real.rpow_zero] using hc.tendsto.comp h0

theorem EDGE_SATURATION_OF_TPC (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (ht : TwinPrimeConjecture) : EdgeSaturation A := by
  unfold EdgeSaturation
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - r))
    obtain ⟨n, hn, hTwin⟩ := ht (max N 2)
    have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hNn : (N : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast ((le_max_left N 2).trans hn)
    have hprod := (div_lt_iff₀ (sub_pos.mpr hr)).mp (hN.trans_le hNn)
    have hd : 1 / (n : ℝ) < 1 - r :=
      (div_lt_iff₀ hnpos).mpr (by nlinarith)
    have hnode : r < edgeNode n := by
      unfold edgeNode
      rw [max_eq_left hn2]
      linarith
    have hlim : Tendsto (fun k : ℕ =>
        (atomMass A n)^((k : ℝ)⁻¹) * edgeNode n) atTop (𝓝 (edgeNode n)) := by
      simpa only [one_mul] using
        (const_root_tendsto_one (atomMass A n) (mass_pos_of_twin A hA hTwin)).mul
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => edgeNode n) atTop (𝓝 (edgeNode n)))
    filter_upwards [(tendsto_order.1 hlim).1 r hnode, eventually_ge_atTop (1 : ℕ)] with k hlow hk
    exact hlow.trans_le (rootMoment_lower_atom A hA n (by omega))
  · intro r hr
    exact Eventually.of_forall (fun k => (rootMoment_le_one A hA k).trans_lt hr)

theorem TPC_OF_EDGE_SATURATION (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (hEdge : EdgeSaturation A) : TwinPrimeConjecture := by
  classical
  intro R
  by_contra hnone
  have hEmpty : ∀ n : ℕ, R ≤ n → ¬ TwinAt n :=
    fun n hn ht => hnone ⟨n, hn, ht⟩
  have he : ∀ᶠ k : ℕ in atTop, edgeNode R < rootMoment A k :=
    (tendsto_order.1 hEdge).1 _ (edgeNode_bounds R).2
  have hb : ∀ᶠ k : ℕ in atTop, rootMoment A k ≤ edgeNode R := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    exact rootMoment_upper_empty_tail A hA R hEmpty (by omega)
  obtain ⟨k, hk, hk'⟩ := (he.and hb).exists
  exact (not_lt_of_ge hk') hk

theorem TPC_IFF_SHIFTED_EDGE_SATURATION (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) :
    TwinPrimeConjecture ↔ EdgeSaturation A :=
  ⟨EDGE_SATURATION_OF_TPC A hA, TPC_OF_EDGE_SATURATION A hA⟩

theorem HXY_IFF_SHIFTED_EDGE_OF_READOUT (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) :
    HXY.HXYClosure A ↔ EdgeSaturation A := by
  constructor
  · intro h
    exact EDGE_SATURATION_OF_TPC A hA (HXY.HXY_TPC_CONDITIONAL A h).2.2
  · intro h
    exact HXY.HXY_of_two_inputs A hA
      (UNBOUNDED_TRACE_OF_TPC A hA (TPC_OF_EDGE_SATURATION A hA h))

theorem SHIFTED_EDGE_GP_GGH_HXY_TPC (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) (hEdge : EdgeSaturation A) :
    HXY.HXYClosure A ∧ GPTailFloor ∧ GGHTailSaturation ∧ TwinPrimeConjecture := by
  have hH := (HXY_IFF_SHIFTED_EDGE_OF_READOUT A hA).mpr hEdge
  exact ⟨hH, HXY.HXY_TPC_CONDITIONAL A hH⟩

end AttackOnTPC.ShiftedHausdorff
