import MasterPackage.IndependentMovingGramRoot_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.IndependentObservableGramEnergy

open IndependentPoissonResidueEdges IndependentFixedHeightKernel
open IndependentNormalizedHerglotzEdges IndependentFixedHeightInverse
open IndependentPoissonQuadraticEdges IndependentMovingGramRoot

/-! SOURCE PREPARED / UNCOMPILED. No new axiom.
The actual fixed-height Poisson probe pairing is the limit of finite
Gram energies with a geometric enclosure uniform in the raw tower. -/

theorem shifted_dyadic_hasSum (N : ℕ) (c : ℝ) :
    HasSum (fun n : ℕ => c * dyadicWeight (n+N)) (2*c*dyadicWeight N) := by
  have hs := dyadicWeight_hasSum.mul_left (c * dyadicWeight N)
  have heq : (fun n : ℕ => c * dyadicWeight (n+N)) =
      (fun n => (c*dyadicWeight N)*dyadicWeight n) := by
    funext n
    unfold dyadicWeight
    rw [pow_add]
    ring
  rw [heq]
  convert hs using 1 <;> ring

/-- A reusable absolute tail bound for every geometrically dominated series. -/
theorem geometric_prefix_error (f : ℕ → ℝ) (c : ℝ)
    (h : ∀ n, |f n| ≤ c * dyadicWeight n) (N : ℕ) :
    |(∑' n, f n) - ∑ n ∈ Finset.range N, f n| ≤ 2*c*dyadicWeight N := by
  have hs : Summable f :=
    (dyadicWeight_hasSum.summable.mul_left c).of_norm_bounded
      (fun n => by rw [Real.norm_eq_abs]; exact h n)
  have hsplit := hs.sum_add_tsum_nat_add N
  have heq : (∑' n, f n) - (∑ n ∈ Finset.range N, f n) =
      ∑' n : ℕ, f (n+N) := by
    rw [← hsplit]
    ring
  rw [heq, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (shifted_dyadic_hasSum N c)
    (fun n => by rw [Real.norm_eq_abs]; exact h (n+N))

def probeTerm (a b : ℕ → ℝ) (m n : ℕ) : ℝ :=
  massDifference a b n * poissonKernel m n fixedHeight

theorem probeTerm_abs_le (a b : ℕ → ℝ) (m n : ℕ) :
    |probeTerm a b m n| ≤ 2*dyadicWeight n := by
  unfold probeTerm
  rw [abs_mul, abs_of_nonneg (poissonKernel_nonneg m n fixedHeight)]
  calc
    _ ≤ |massDifference a b n| * 1 :=
      mul_le_mul_of_nonneg_left (poissonKernel_le_one m n fixedHeight_pos) (abs_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact abs_massDifference_le_weight a b n

theorem FIXED_PROBE_EQ_SUM (a b : ℕ → ℝ) (m : ℕ) :
    fixedProbeDifference a b m = ∑' n : ℕ, probeTerm a b m n := by
  unfold fixedProbeDifference encodedPoissonProbe
  rw [← (encodedPoisson_summable a m fixedHeight_pos).tsum_sub
    (encodedPoisson_summable b m fixedHeight_pos)]
  apply tsum_congr
  intro n
  unfold probeTerm massDifference
  ring

theorem fixedProbeDifference_abs_le_four (a b : ℕ → ℝ) (m : ℕ) :
    |fixedProbeDifference a b m| ≤ 4 := by
  rw [FIXED_PROBE_EQ_SUM, ← Real.norm_eq_abs]
  have h := tsum_of_norm_bounded (dyadicWeight_hasSum.mul_left (2 : ℝ))
    (fun n => by rw [Real.norm_eq_abs]; exact probeTerm_abs_le a b m n)
  norm_num at h
  exact h

def prefixProbe (a b : ℕ → ℝ) (m N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, probeTerm a b m n

theorem FIXED_PROBE_GEOMETRIC_TAIL (a b : ℕ → ℝ) (m N : ℕ) :
    |fixedProbeDifference a b m - prefixProbe a b m N| ≤ 4*dyadicWeight N := by
  rw [FIXED_PROBE_EQ_SUM]
  have h := geometric_prefix_error (probeTerm a b m) 2 (probeTerm_abs_le a b m) N
  norm_num [prefixProbe] at h ⊢
  exact h

def observableTerm (a b : ℕ → ℝ) (m : ℕ) : ℝ :=
  massDifference a b m * fixedProbeDifference a b m

def observableEnergy (a b : ℕ → ℝ) : ℝ :=
  ∑' m : ℕ, observableTerm a b m

theorem observableTerm_abs_le (a b : ℕ → ℝ) (m : ℕ) :
    |observableTerm a b m| ≤ 8*dyadicWeight m := by
  unfold observableTerm
  rw [abs_mul]
  have h := mul_le_mul (abs_massDifference_le_weight a b m)
    (fixedProbeDifference_abs_le_four a b m) (abs_nonneg _)
    (mul_nonneg (by norm_num) (dyadicWeight_pos m).le)
  nlinarith only [h]

theorem observableTerm_summable (a b : ℕ → ℝ) :
    Summable (observableTerm a b) :=
  (dyadicWeight_hasSum.summable.mul_left (8 : ℝ)).of_norm_bounded
    (fun m => by rw [Real.norm_eq_abs]; exact observableTerm_abs_le a b m)

def prefixObservable (a b : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.range N, observableTerm a b m

theorem OBSERVABLE_OUTER_TAIL (a b : ℕ → ℝ) (N : ℕ) :
    |observableEnergy a b - prefixObservable a b N| ≤ 16*dyadicWeight N := by
  have h := geometric_prefix_error (observableTerm a b) 8 (observableTerm_abs_le a b) N
  norm_num [observableEnergy, prefixObservable] at h ⊢
  exact h

theorem finiteGram_eq_prefix_pairing (a b : ℕ → ℝ) (N : ℕ) :
    fixedPoissonEnergy (Finset.range N) (massDifference a b) =
      ∑ m ∈ Finset.range N, massDifference a b m * prefixProbe a b m N := by
  unfold fixedPoissonEnergy quadraticForm prefixProbe
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  unfold probeTerm
  ring

theorem finite_abs_mass_sum_le_four (a b : ℕ → ℝ) (N : ℕ) :
    (∑ m ∈ Finset.range N, |massDifference a b m|) ≤ 4 := by
  have hs := dyadicWeight_hasSum.mul_left (2 : ℝ)
  calc
    _ ≤ ∑ m ∈ Finset.range N, 2*dyadicWeight m :=
      Finset.sum_le_sum (fun m _ => abs_massDifference_le_weight a b m)
    _ ≤ ∑' m, 2*dyadicWeight m :=
      hs.summable.sum_le_tsum _ (fun m _ => mul_nonneg (by norm_num) (dyadicWeight_pos m).le)
    _ = _ := by rw [hs.tsum_eq]; norm_num

theorem OBSERVABLE_INNER_TAIL (a b : ℕ → ℝ) (N : ℕ) :
    |prefixObservable a b N -
      fixedPoissonEnergy (Finset.range N) (massDifference a b)| ≤ 16*dyadicWeight N := by
  rw [finiteGram_eq_prefix_pairing]
  unfold prefixObservable observableTerm
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ m ∈ Finset.range N,
      |massDifference a b m * fixedProbeDifference a b m -
        massDifference a b m * prefixProbe a b m N| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range N, |massDifference a b m| * (4*dyadicWeight N) := by
      apply Finset.sum_le_sum
      intro m _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (FIXED_PROBE_GEOMETRIC_TAIL a b m N) (abs_nonneg _)
    _ = (∑ m ∈ Finset.range N, |massDifference a b m|) * (4*dyadicWeight N) := by
      rw [Finset.sum_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (finite_abs_mass_sum_le_four a b N)
        (mul_nonneg (by norm_num) (dyadicWeight_pos N).le)
      nlinarith only [h]

theorem OBSERVABLE_GRAM_GEOMETRIC_ENCLOSURE (a b : ℕ → ℝ) (N : ℕ) :
    |observableEnergy a b -
      fixedPoissonEnergy (Finset.range N) (massDifference a b)| ≤ 32*dyadicWeight N := by
  rw [show observableEnergy a b - fixedPoissonEnergy (Finset.range N) (massDifference a b) =
    (observableEnergy a b - prefixObservable a b N) +
      (prefixObservable a b N - fixedPoissonEnergy (Finset.range N) (massDifference a b)) by ring]
  have h := abs_add_le (observableEnergy a b - prefixObservable a b N)
    (prefixObservable a b N - fixedPoissonEnergy (Finset.range N) (massDifference a b))
  linarith only [h, OBSERVABLE_OUTER_TAIL a b N, OBSERVABLE_INNER_TAIL a b N]

theorem finiteGram_tendsto_observableEnergy (a b : ℕ → ℝ) :
    Tendsto (fun N => fixedPoissonEnergy (Finset.range N) (massDifference a b))
      atTop (𝓝 (observableEnergy a b)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := DYADIC_MASS_TAIL (ε/16) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  linarith [OBSERVABLE_GRAM_GEOMETRIC_ENCLOSURE a b n, hN n hn]

theorem OBSERVABLE_ENERGY_COERCIVE (a b : ℕ → ℝ) :
    squareError a b / 2 ≤ observableEnergy a b ∧
      observableEnergy a b ≤ 3*squareError a b/2 := by
  have hs : Tendsto (fun N => squareMass (Finset.range N) (massDifference a b))
      atTop (𝓝 (squareError a b)) :=
    (massDifference_sq_summable a b).hasSum.tendsto_sum_nat
  have he := finiteGram_tendsto_observableEnergy a b
  have hl := le_of_tendsto_of_tendsto'
    (hs.div_const 2) he
    (fun N => (FIXED_POISSON_ENERGY_COERCIVE (Finset.range N) (massDifference a b)).1)
  have hu : Tendsto (fun N => 3*squareMass (Finset.range N) (massDifference a b)/2)
      atTop (𝓝 (3*squareError a b/2)) :=
    (tendsto_const_nhds.mul hs).div_const 2
  exact ⟨hl, le_of_tendsto_of_tendsto' he hu
    (fun N => (FIXED_POISSON_ENERGY_COERCIVE (Finset.range N) (massDifference a b)).2)⟩

/-- For any cofinal coordinate budget, the full and finite energies
have identical zero-limit conditions. -/
theorem OBSERVABLE_ZERO_IFF_MOVING_GRAM_ZERO
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) :
    Tendsto (fun r => observableEnergy (a r) b) atTop (𝓝 0) ↔
      Tendsto (movingGramEnergy cut a b) atTop (𝓝 0) := by
  have hw : Tendsto dyadicWeight atTop (𝓝 (0 : ℝ)) := by
    unfold dyadicWeight
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (by norm_num [Real.norm_eq_abs] : ‖(1 / 2 : ℝ)‖ < 1)
  have he : Tendsto (fun r => (32 : ℝ)*dyadicWeight (cut r)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (32 : ℝ)) atTop (𝓝 32)).mul
        (hw.comp hc)
  have hb (r : ℕ) :
      dist (observableEnergy (a r) b) (movingGramEnergy cut a b r) ≤
        32*dyadicWeight (cut r) := by
    rw [Real.dist_eq]
    exact OBSERVABLE_GRAM_GEOMETRIC_ENCLOSURE (a r) b (cut r)
  constructor
  · intro h
    rw [Metric.tendsto_atTop] at h he ⊢
    intro ε hε
    obtain ⟨R, hR⟩ := h (ε/2) (by linarith)
    obtain ⟨S, hS⟩ := he (ε/2) (by linarith)
    refine ⟨max R S, fun r hr => ?_⟩
    have hrR := (le_max_left R S).trans hr
    have hrS := (le_max_right R S).trans hr
    have ht := dist_triangle (movingGramEnergy cut a b r)
      (observableEnergy (a r) b) 0
    have hsmall := hS r hrS
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (by norm_num) (dyadicWeight_pos (cut r)).le)] at hsmall
    rw [dist_comm (movingGramEnergy cut a b r) (observableEnergy (a r) b)] at ht
    linarith only [ht, hb r, hsmall, hR r hrR]
  · intro h
    rw [Metric.tendsto_atTop] at h he ⊢
    intro ε hε
    obtain ⟨R, hR⟩ := h (ε/2) (by linarith)
    obtain ⟨S, hS⟩ := he (ε/2) (by linarith)
    refine ⟨max R S, fun r hr => ?_⟩
    have hrR := (le_max_left R S).trans hr
    have hrS := (le_max_right R S).trans hr
    have ht := dist_triangle (observableEnergy (a r) b)
      (movingGramEnergy cut a b r) 0
    have hsmall := hS r hrS
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (by norm_num) (dyadicWeight_pos (cut r)).le)] at hsmall
    linarith only [ht, hb r, hsmall, hR r hrR]

theorem OBSERVABLE_ZERO_IFF_RAW_COORDINATES
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) :
    Tendsto (fun r => observableEnergy (a r) b) atTop (𝓝 0) ↔
      (∀ n : ℕ, Tendsto (fun r => a r n) atTop (𝓝 (b n))) :=
  (OBSERVABLE_ZERO_IFF_MOVING_GRAM_ZERO id tendsto_id a b).trans
    (MOVING_GRAM_ZERO_IFF_COORDINATES id tendsto_id a b)

#print axioms OBSERVABLE_ZERO_IFF_RAW_COORDINATES

#print axioms geometric_prefix_error
#print axioms FIXED_PROBE_GEOMETRIC_TAIL
#print axioms OBSERVABLE_GRAM_GEOMETRIC_ENCLOSURE
#print axioms OBSERVABLE_ENERGY_COERCIVE

end MasterPackage.IndependentObservableGramEnergy
