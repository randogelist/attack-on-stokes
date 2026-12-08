import MasterPackage.IndependentPoissonQuadraticEdges_uncompiled
import MasterPackage.IndependentFixedHeightInverse_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.IndependentMovingGramRoot

open IndependentNormalizedHerglotzEdges IndependentFixedHeightInverse
open IndependentPoissonQuadraticEdges

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
The actual finite Poisson quadratic form, with a growing index budget,
is equivalent to raw coordinate convergence. It does not need to
evaluate a countable sum of profile values at each cutoff.
The budget may grow at any cofinal rate.
-/

theorem massDifference_sq_le_weight (a b : ℕ → ℝ) (n : ℕ) :
    (massDifference a b n)^2 ≤ 8 * dyadicWeight n := by
  have ha := abs_massDifference_le_four a b n
  have hb := abs_massDifference_le_weight a b n
  have h1 := mul_le_mul_of_nonneg_right ha (abs_nonneg (massDifference a b n))
  have h2 := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 4)
  nlinarith only [h1, h2, sq_abs (massDifference a b n)]

theorem massDifference_sq_summable (a b : ℕ → ℝ) :
    Summable (fun n => (massDifference a b n)^2) := by
  apply (dyadicWeight_hasSum.summable.mul_left (8 : ℝ)).of_nonneg_of_le
  · intro n
    exact sq_nonneg _
  · exact massDifference_sq_le_weight a b

def squareError (a b : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, (massDifference a b n)^2

theorem squareError_nonneg (a b : ℕ → ℝ) : 0 ≤ squareError a b :=
  tsum_nonneg (fun _ => sq_nonneg _)

theorem finite_squareMass_le_squareError (s : Finset ℕ) (a b : ℕ → ℝ) :
    squareMass s (massDifference a b) ≤ squareError a b :=
  (massDifference_sq_summable a b).sum_le_tsum s (fun _ _ => sq_nonneg _)

theorem COORDINATES_TO_SQUARE_ERROR_ZERO
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (h : ∀ n : ℕ, Tendsto (fun r => a r n) atTop (𝓝 (b n))) :
    Tendsto (fun r => squareError (a r) b) atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℕ => ∑' n : ℕ, (massDifference (a r) b n)^2)
      atTop (𝓝 (∑' _n : ℕ, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence
      (bound := fun n => 8 * dyadicWeight n)
      (dyadicWeight_hasSum.summable.mul_left (8 : ℝ))
    · intro n
      have hm := (ENCODED_MASS_CONVERGENCE_IFF n (fun r => a r n) (b n)).mpr (h n)
      have hd : Tendsto (fun r => massDifference (a r) b n) atTop (𝓝 0) := by
        simpa [massDifference] using hm.sub
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => encodedMass n (b n))
            atTop (𝓝 (encodedMass n (b n))))
      simpa using hd.pow 2
    · exact Eventually.of_forall (fun r n => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact massDifference_sq_le_weight (a r) b n)
  simpa [squareError] using ht

def movingGramEnergy (cut : ℕ → ℕ) (a : ℕ → ℕ → ℝ)
    (b : ℕ → ℝ) (r : ℕ) : ℝ :=
  fixedPoissonEnergy (Finset.range (cut r)) (massDifference (a r) b)

theorem movingGramEnergy_nonneg (cut : ℕ → ℕ)
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (r : ℕ) :
    0 ≤ movingGramEnergy cut a b r :=
  fixedPoissonEnergy_nonneg _ _

theorem movingGramEnergy_upper (cut : ℕ → ℕ)
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (r : ℕ) :
    movingGramEnergy cut a b r ≤ 3 * squareError (a r) b / 2 := by
  have h1 := (FIXED_POISSON_ENERGY_COERCIVE
    (Finset.range (cut r)) (massDifference (a r) b)).2
  have h2 := finite_squareMass_le_squareError (Finset.range (cut r)) (a r) b
  unfold movingGramEnergy
  linarith

theorem COORDINATES_TO_MOVING_GRAM_ZERO
    (cut : ℕ → ℕ) (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (h : ∀ n : ℕ, Tendsto (fun r => a r n) atTop (𝓝 (b n))) :
    Tendsto (movingGramEnergy cut a b) atTop (𝓝 0) := by
  have hs := COORDINATES_TO_SQUARE_ERROR_ZERO a b h
  rw [Metric.tendsto_atTop] at hs ⊢
  intro ε hε
  obtain ⟨R, hR⟩ := hs (ε / 2) (by linarith)
  refine ⟨R, fun r hr => ?_⟩
  have hh := hR r hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (squareError_nonneg (a r) b)] at hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (movingGramEnergy_nonneg cut a b r)]
  linarith [movingGramEnergy_upper cut a b r]

/-- Every fixed coordinate is eventually in a cofinal finite budget.
The coercive lower bound then recovers that original signed coordinate. -/
theorem MOVING_GRAM_ZERO_TO_COORDINATES
    (cut : ℕ → ℕ) (hcut : Tendsto cut atTop atTop)
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (h : Tendsto (movingGramEnergy cut a b) atTop (𝓝 0)) :
    ∀ n : ℕ, Tendsto (fun r => a r n) atTop (𝓝 (b n)) := by
  intro n
  apply (ENCODED_MASS_CONVERGENCE_IFF n (fun r => a r n) (b n)).mp
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hb : ∀ᶠ r : ℕ in atTop, n + 1 ≤ cut r :=
    (tendsto_atTop.1 hcut) (n+1)
  obtain ⟨B, hB⟩ := eventually_atTop.1 hb
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp h) (ε^2 / 2) (by positivity)
  refine ⟨max B R, fun r hr => ?_⟩
  have hrB := (le_max_left B R).trans hr
  have hrR := (le_max_right B R).trans hr
  have hm : n ∈ Finset.range (cut r) := Finset.mem_range.mpr (by
    have := hB r hrB
    omega)
  have hc := SINGLE_COORDINATE_SQUARE_LE_ENERGY (Finset.range (cut r))
    (massDifference (a r) b) n hm
  have he := hR r hrR
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (movingGramEnergy_nonneg cut a b r)] at he
  rw [Real.dist_eq]
  change |massDifference (a r) b n| < ε
  by_contra! hbad
  have hsq := mul_le_mul hbad hbad hε.le (abs_nonneg (massDifference (a r) b n))
  change (massDifference (a r) b n)^2 ≤ 2 * movingGramEnergy cut a b r at hc
  nlinarith only [hsq, sq_abs (massDifference (a r) b n), hc, he]

theorem MOVING_GRAM_ZERO_IFF_COORDINATES
    (cut : ℕ → ℕ) (hcut : Tendsto cut atTop atTop)
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) :
    Tendsto (movingGramEnergy cut a b) atTop (𝓝 0) ↔
      (∀ n : ℕ, Tendsto (fun r => a r n) atTop (𝓝 (b n))) :=
  ⟨MOVING_GRAM_ZERO_TO_COORDINATES cut hcut a b,
    COORDINATES_TO_MOVING_GRAM_ZERO cut a b⟩

#print axioms massDifference_sq_summable
#print axioms COORDINATES_TO_SQUARE_ERROR_ZERO
#print axioms MOVING_GRAM_ZERO_IFF_COORDINATES

end MasterPackage.IndependentMovingGramRoot
