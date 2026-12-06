import OddZetaConditional.OddZetaUniformStructuralClosure

/-!
# Exact GP ray-score saturation for the canonical odd-zeta conjecture

The rational function below is the project GP correction score on the
normalized minimizing direction of the denominator-weighted Gram model:
residual 1, readout t, and squared correction norm gamma*t^2.
Its complete-square identity and rational optimum are proved here.

The full finite-dimensional identification with Spine/M04/DualGP.lean is
derived on paper in CONJECTURE_ZETA_ODD_PROJECT_LINKS.md. This module
formalizes the reduced scalar identity, not a native import of the NSE model.
No research axiom or omitted proof is introduced.
PREPARED_SOURCE: static preparation; matching native evidence is separate.
-/

set_option autoImplicit false

namespace AttackOnZeta.ConjectureZetaOddGPAttachment

open UniformAdjacentAdmission UniformAdjacentSaturation

/-- GP score for a scalar multiple of a normalized minimizing correction. -/
def gpRayScore (gamma t : ℚ) : ℚ :=
  1 - (1 - t) ^ 2 - gamma * t ^ 2

theorem gpRayScore_completion (gamma t : ℚ) (hgamma : 0 < gamma) :
    gpRayScore gamma t + (1 + gamma) * (t - 1 / (1 + gamma)) ^ 2 =
      1 / (1 + gamma) := by
  have hd : 1 + gamma ≠ 0 := by linarith only [hgamma]
  unfold gpRayScore
  field_simp [hd] <;> ring

theorem gpRayScore_le_optimum (gamma t : ℚ) (hgamma : 0 < gamma) :
    gpRayScore gamma t ≤ 1 / (1 + gamma) := by
  have hc := gpRayScore_completion gamma t hgamma
  have hn : 0 ≤ (1 + gamma) * (t - 1 / (1 + gamma)) ^ 2 :=
    mul_nonneg (by linarith only [hgamma]) (sq_nonneg _)
  linarith only [hc, hn]

theorem gpRayScore_optimum (gamma : ℚ) (hgamma : 0 < gamma) :
    gpRayScore gamma (1 / (1 + gamma)) = 1 / (1 + gamma) := by
  simpa only [sub_self, zero_pow, mul_zero, add_zero] using
    gpRayScore_completion gamma (1 / (1 + gamma)) hgamma

/-- The exact finite arithmetic certificate is equivalent to a rational
GP correction exceeding the same budget threshold. -/
theorem adjacentCheck_iff_gpRayWitness
    (r : ℕ → ℕ → ℚ) (B J n : ℕ) (hcost : 0 < cost r J n) :
    AdjacentCheck r B J n ↔
      ∃ t : ℚ, (B : ℚ) / ((B : ℚ) + 1) < gpRayScore (cost r J n) t := by
  constructor
  · intro hc
    refine ⟨1 / (1 + cost r J n), ?_⟩
    rw [gpRayScore_optimum (cost r J n) hcost]
    exact (adjacentCheck_iff_scoreCheck r B J n hcost.le).mp hc
  · rintro ⟨t, ht⟩
    apply (adjacentCheck_iff_scoreCheck r B J n hcost.le).mpr
    exact ht.trans_le (gpRayScore_le_optimum (cost r J n) t hcost)

def UniformCanonicalGPAdmission : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ B : ℕ, 1 ≤ B → ∃ J n : ℕ, ∃ t : ℚ,
    (B : ℚ) / ((B : ℚ) + 1) <
      gpRayScore (cost (OddZetaEulerHankel.hankelRoot k) J n) t

/-- An exact equivalent formulation of the unchanged arithmetic anchor.
The thresholds tend to one; a single positive GP floor does not suffice. -/
theorem CONJECTURE_ZETA_ODD_IFF_UNIFORM_CANONICAL_GP_ADMISSION :
    CONJECTURE_ZETA_ODD ↔ UniformCanonicalGPAdmission := by
  have hcost : ∀ k : ℕ, 1 ≤ k → ∀ J n : ℕ,
      0 < cost (OddZetaEulerHankel.hankelRoot k) J n :=
    ConjectureZetaOdd.StructuralProviders.cost_pos
      OddZetaUniformStructuralClosure.canonicalStructuralProviders
  constructor
  · intro h k hk B hB
    obtain ⟨J, n, hc⟩ := h k hk B hB
    obtain ⟨t, ht⟩ := (adjacentCheck_iff_gpRayWitness
      (OddZetaEulerHankel.hankelRoot k) B J n (hcost k hk J n)).mp hc
    exact ⟨J, n, t, ht⟩
  · intro h k hk B hB
    obtain ⟨J, n, t, ht⟩ := h k hk B hB
    exact ⟨J, n, (adjacentCheck_iff_gpRayWitness
      (OddZetaEulerHankel.hankelRoot k) B J n (hcost k hk J n)).mpr ⟨t, ht⟩⟩

end AttackOnZeta.ConjectureZetaOddGPAttachment
