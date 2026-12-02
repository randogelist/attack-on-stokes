import Emperor.Index
import SingularClosure.TorusGalerkinSobolev

/-! Comparison with the unscaled Euclidean valuation length and the vector norm. -/

noncomputable section

open scoped BigOperators

namespace Emperor

/-- Euclidean length of the integer valuation vector. -/
def frequencyLength (k : Freq) : ℝ :=
  Real.sqrt (SingularClosure.galerkinFreqSq k : ℝ)

def valuationLength (g : PrimeIndex) : ℝ := frequencyLength (valuation g)

theorem frequencyLength_nonneg (k : Freq) : 0 ≤ frequencyLength k :=
  Real.sqrt_nonneg _

theorem frequencyLength_sq (k : Freq) :
    frequencyLength k ^ 2 = (SingularClosure.galerkinFreqSq k : ℝ) := by
  apply Real.sq_sqrt
  exact_mod_cast SingularClosure.galerkinFreqSq_nonneg k

theorem frequencyLength_sq_eq_sum (k : Freq) :
    frequencyLength k ^ 2 = ∑ i : Fin 3, (k i : ℝ) ^ 2 := by
  rw [frequencyLength_sq]
  unfold SingularClosure.galerkinFreqSq
  push_cast <;> rfl

theorem weight_sq_frequencyLength (k : Freq) :
    weight k ^ 2 = 1 + (2 * Real.pi * frequencyLength k) ^ 2 := by
  rw [SingularClosure.torusSobolevWeight_sq, mul_pow (2 * Real.pi) (frequencyLength k) 2,
    frequencyLength_sq]

theorem one_add_length_le_weight (k : Freq) :
    1 + frequencyLength k ≤ 2 * weight k := by
  have hc : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hr := frequencyLength_nonneg k
  have hscale : 0 ≤ 2 * Real.pi * frequencyLength k := mul_nonneg (by linarith) hr
  have h1 : frequencyLength k ≤ 2 * Real.pi * frequencyLength k := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hr
  have h2 : 2 * Real.pi * frequencyLength k ≤ weight k := by
    apply (sq_le_sq₀ hscale (SingularClosure.torusSobolevWeight_pos k).le).mp
    rw [weight_sq_frequencyLength]
    linarith
  linarith [SingularClosure.torusSobolevWeight_one_le k]

theorem weight_le_one_add_length (k : Freq) :
    weight k ≤ (2 * Real.pi) * (1 + frequencyLength k) := by
  have hc : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hscale : 0 ≤ 2 * Real.pi * frequencyLength k :=
    mul_nonneg (by linarith) (frequencyLength_nonneg k)
  have h : weight k ≤ 1 + 2 * Real.pi * frequencyLength k := by
    apply (sq_le_sq₀ (SingularClosure.torusSobolevWeight_pos k).le (by linarith)).mp
    rw [weight_sq_frequencyLength]
    nlinarith only [hscale]
  calc
    _ ≤ _ := h
    _ ≤ (2 * Real.pi) * (1 + frequencyLength k) := by rw [mul_add, mul_one]; linarith

private theorem summable_weight_of_domination {ι : Type*} {u v A : ι → ℝ} {C : ℝ}
    (hu : ∀ x, 0 ≤ u x) (hA : ∀ x, 0 ≤ A x) (h : ∀ x, u x ≤ C * v x)
    (m : ℕ) (hs : Summable (fun x => v x ^ m * A x)) :
    Summable (fun x => u x ^ m * A x) := by
  apply Summable.of_nonneg_of_le (fun x => mul_nonneg (pow_nonneg (hu x) _) (hA x)) _
    (hs.mul_left (C ^ m))
  intro x
  calc
    u x ^ m * A x ≤ (C * v x) ^ m * A x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hu x) (h x) m) (hA x)
    _ = C ^ m * (v x ^ m * A x) := by rw [mul_pow, mul_assoc]

private theorem velocity_norm_le_sum (v : Velocity) : ‖v‖ ≤ ∑ i : Fin 3, ‖v i‖ := by
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg (v i)))).mpr
  intro i
  exact Finset.single_le_sum (fun j _ => norm_nonneg (v j)) (Finset.mem_univ i)

private theorem component_summable_iff_vector {ι : Type*} (u : ι → ℝ)
    (hu : ∀ x, 0 ≤ u x) (b : ι → Velocity) :
    (∀ i : Fin 3, Summable (fun x => u x * ‖b x i‖)) ↔
      Summable (fun x => u x * ‖b x‖) := by
  constructor
  · intro h
    have hs : Summable (fun x : ι => ∑ i : Fin 3, u x * ‖b x i‖) :=
      summable_sum (fun i _ => h i)
    apply Summable.of_nonneg_of_le (fun x => mul_nonneg (hu x) (norm_nonneg _)) _ hs
    intro x
    simpa only [Finset.mul_sum] using
      mul_le_mul_of_nonneg_left (velocity_norm_le_sum (b x)) (hu x)
  · intro h i
    exact Summable.of_nonneg_of_le (fun x => mul_nonneg (hu x) (norm_nonneg _))
      (fun x => mul_le_mul_of_nonneg_left (norm_le_pi_norm (b x) i) (hu x)) h

/-- The arithmetic target expressed with the Euclidean valuation length and vector norm. -/
def EuclideanRapid (b : ArithmeticCoeff) : Prop :=
  ∀ m : ℕ, Summable (fun g : PrimeIndex => (1 + valuationLength g) ^ m * ‖b g‖)

theorem arithmeticRapid_iff_euclideanRapid (b : ArithmeticCoeff) :
    ArithmeticRapid b ↔ EuclideanRapid b := by
  constructor
  · intro h m
    apply (component_summable_iff_vector _ (fun g : PrimeIndex =>
      pow_nonneg (add_nonneg zero_le_one (frequencyLength_nonneg (valuation g))) m) b).mp
    intro i
    exact summable_weight_of_domination
      (fun g : PrimeIndex => add_nonneg zero_le_one (frequencyLength_nonneg (valuation g)))
      (fun g => norm_nonneg (b g i)) (fun g => one_add_length_le_weight (valuation g))
      m (h m i)
  · intro h m i
    have hc := (component_summable_iff_vector _ (fun g : PrimeIndex =>
      pow_nonneg (add_nonneg zero_le_one (frequencyLength_nonneg (valuation g))) m) b).mpr (h m) i
    exact summable_weight_of_domination
      (fun g : PrimeIndex => (SingularClosure.torusSobolevWeight_pos (valuation g)).le)
      (fun g => norm_nonneg (b g i)) (fun g => weight_le_one_add_length (valuation g))
      m hc

theorem euclideanRapid_toArithmetic_iff (a : Coeff) :
    EuclideanRapid (toArithmetic a) ↔ Rapid a :=
  (arithmeticRapid_iff_euclideanRapid (toArithmetic a)).symm.trans (arithmeticRapid_iff a)

end Emperor
