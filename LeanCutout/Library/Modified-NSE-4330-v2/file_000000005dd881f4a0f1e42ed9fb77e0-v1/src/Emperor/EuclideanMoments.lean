import Emperor.Weight
import Emperor.MomentTopology

/-!
Literal valuation-length vector moments

The weight is `1 + valuationLength`, and the summand uses the norm of the whole
coefficient vector.  Two explicit comparisons identify these moments with the
component moments and hence with the independently defined arithmetic topology.
This source is a static candidate; no local Lean execution is asserted.
-/

set_option autoImplicit false

open Filter SingularClosure
open scoped BigOperators Topology

namespace Emperor

noncomputable section

/-- The literal valuation-length moment of a whole coefficient vector. -/
def euclideanMoment (m : ℕ) (b : ArithmeticCoeff) : ℝ :=
  ∑' g : PrimeIndex, (1 + valuationLength g) ^ m * ‖b g‖

/-- Every literal vector moment of the arithmetic difference tends to zero. -/
def EuclideanMomentConverges {ι : Type*} (l : Filter ι)
    (u : ι → ArithmeticField) (b : ArithmeticField) : Prop :=
  ∀ m : ℕ, Tendsto (fun x => euclideanMoment m ((u x).val - b.val)) l (𝓝 0)

private theorem one_add_valuationLength_nonneg (g : PrimeIndex) :
    0 ≤ 1 + valuationLength g :=
  add_nonneg zero_le_one (frequencyLength_nonneg (valuation g))

private theorem vectorNorm_le_componentNorms (v : Velocity) :
    ‖v‖ ≤ ∑ i : Fin 3, ‖v i‖ := by
  apply (pi_norm_le_iff_of_nonneg
    (Finset.sum_nonneg (fun i _ => norm_nonneg (v i)))).mpr
  intro i
  exact Finset.single_le_sum (fun j _ => norm_nonneg (v j)) (Finset.mem_univ i)

theorem euclideanMoment_nonneg (m : ℕ) (b : ArithmeticCoeff) :
    0 ≤ euclideanMoment m b :=
  tsum_nonneg (fun g => mul_nonneg
    (pow_nonneg (one_add_valuationLength_nonneg g) m) (norm_nonneg _))

/-- Replacing the weight and combining the three components costs at most `2^m`. -/
theorem euclideanMoment_le_componentMoments (m : ℕ) (b : ArithmeticCoeff)
    (hb : ArithmeticRapid b) :
    euclideanMoment m b ≤ (2 : ℝ) ^ m * ∑ i : Fin 3, arithmeticMoment m i b := by
  have he : Summable (fun g : PrimeIndex =>
      (1 + valuationLength g) ^ m * ‖b g‖) :=
    (arithmeticRapid_iff_euclideanRapid b).1 hb m
  have hs : Summable (fun g : PrimeIndex =>
      ∑ i : Fin 3, weight (valuation g) ^ m * ‖b g i‖) :=
    summable_sum (fun i _ => hb m i)
  have hpoint (g : PrimeIndex) :
      (1 + valuationLength g) ^ m * ‖b g‖ ≤
        (2 : ℝ) ^ m * ∑ i : Fin 3, weight (valuation g) ^ m * ‖b g i‖ := by
    calc
      _ ≤ (2 * weight (valuation g)) ^ m * ‖b g‖ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (one_add_valuationLength_nonneg g)
            (one_add_length_le_weight (valuation g)) m) (norm_nonneg _)
      _ ≤ (2 * weight (valuation g)) ^ m * ∑ i : Fin 3, ‖b g i‖ :=
        mul_le_mul_of_nonneg_left (vectorNorm_le_componentNorms (b g))
          (pow_nonneg (mul_nonneg (by norm_num)
            (torusSobolevWeight_pos (valuation g)).le) m)
      _ = _ := by rw [mul_pow, ← Finset.mul_sum, mul_assoc]
  calc
    euclideanMoment m b ≤
        ∑' g : PrimeIndex, (2 : ℝ) ^ m *
          ∑ i : Fin 3, weight (valuation g) ^ m * ‖b g i‖ :=
      he.tsum_le_tsum hpoint (hs.mul_left ((2 : ℝ) ^ m))
    _ = (2 : ℝ) ^ m * ∑ i : Fin 3, arithmeticMoment m i b := by
      rw [tsum_mul_left]
      exact congrArg (fun r : ℝ => (2 : ℝ) ^ m * r)
        (Summable.tsum_finsetSum (fun i _ => hb m i))

/-- A component moment is bounded by the literal vector moment with factor `(2*pi)^m`. -/
theorem componentMoment_le_euclideanMoment (m : ℕ) (i : Fin 3)
    (b : ArithmeticCoeff) (hb : ArithmeticRapid b) :
    arithmeticMoment m i b ≤ (2 * Real.pi) ^ m * euclideanMoment m b := by
  have he : Summable (fun g : PrimeIndex =>
      (1 + valuationLength g) ^ m * ‖b g‖) :=
    (arithmeticRapid_iff_euclideanRapid b).1 hb m
  have hpoint (g : PrimeIndex) :
      weight (valuation g) ^ m * ‖b g i‖ ≤
        (2 * Real.pi) ^ m * ((1 + valuationLength g) ^ m * ‖b g‖) := by
    calc
      _ ≤ ((2 * Real.pi) * (1 + valuationLength g)) ^ m * ‖b g i‖ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (torusSobolevWeight_pos (valuation g)).le
            (weight_le_one_add_length (valuation g)) m) (norm_nonneg _)
      _ ≤ ((2 * Real.pi) * (1 + valuationLength g)) ^ m * ‖b g‖ :=
        mul_le_mul_of_nonneg_left (norm_le_pi_norm (b g) i)
          (pow_nonneg (mul_nonneg (by positivity)
            (one_add_valuationLength_nonneg g)) m)
      _ = _ := by rw [mul_pow, mul_assoc]
  calc
    arithmeticMoment m i b ≤
        ∑' g : PrimeIndex, (2 * Real.pi) ^ m *
          ((1 + valuationLength g) ^ m * ‖b g‖) :=
      (hb m i).tsum_le_tsum hpoint (he.mul_left ((2 * Real.pi) ^ m))
    _ = (2 * Real.pi) ^ m * euclideanMoment m b := tsum_mul_left

/-- Component and literal vector moments detect exactly the same arbitrary filter limits. -/
theorem arithmeticMomentConverges_iff_euclideanMomentConverges
    {ι : Type*} (l : Filter ι) (u : ι → ArithmeticField) (b : ArithmeticField) :
    ArithmeticMomentConverges l (fun x => (u x).val) b.val ↔
      EuclideanMomentConverges l u b := by
  constructor
  · intro h m
    apply squeeze_zero (fun x => euclideanMoment_nonneg m ((u x).val - b.val))
      (fun x => euclideanMoment_le_componentMoments m ((u x).val - b.val)
        (arithmeticRapid_sub (u x) b))
    have hs : Tendsto
        (fun x => ∑ i : Fin 3, arithmeticMoment m i ((u x).val - b.val))
        l (𝓝 (∑ _i : Fin 3, (0 : ℝ))) :=
      tendsto_finsetSum _ (fun i _ => h m i)
    have hs0 : Tendsto
        (fun x => ∑ i : Fin 3, arithmeticMoment m i ((u x).val - b.val))
        l (𝓝 (0 : ℝ)) := by
      simpa only [Finset.sum_const_zero] using hs
    simpa only [mul_zero] using hs0.const_mul ((2 : ℝ) ^ m)
  · intro h m i
    apply squeeze_zero (fun x => tsum_nonneg (fun g =>
      mul_nonneg (pow_nonneg (torusSobolevWeight_pos (valuation g)).le m)
        (norm_nonneg _)))
      (fun x => componentMoment_le_euclideanMoment m i ((u x).val - b.val)
        (arithmeticRapid_sub (u x) b))
    simpa only [mul_zero] using (h m).const_mul ((2 * Real.pi) ^ m)

/-- The independently defined arithmetic topology has the literal vector-moment limits. -/
theorem arithmetic_tendsto_iff_euclideanMoments {ι : Type*} (l : Filter ι)
    (u : ι → ArithmeticField) (b : ArithmeticField) :
    Tendsto u l (𝓝 b) ↔ EuclideanMomentConverges l u b :=
  (arithmetic_tendsto_iff_weightedMoments l u b).trans
    (arithmeticMomentConverges_iff_euclideanMomentConverges l u b)

end

end Emperor
