import KTheta6N.Spine.EnergyBlockExpansion
import KTheta6N.Spine.KThetaH1TrialConstant

/-!
Internal uncompiled candidate for the 19/6 H1 block allowance. Conditional finite-sum transfer from a
per-arc smoothing estimate to the actual frozen cross block. The per-arc
estimate (e.g. via Jensen and a small-ball bound), identification of the arc potentials, logarithmic integrability,
and the final H1 theorem remain unproved here. No Lean run or audit.
-/

open Finset
open scoped BigOperators
namespace KTheta.H1CrossJensenThree
noncomputable section

/-- `u j z` is intended to be the normalized logarithmic potential of the
j-th frozen comparison arc at z; no analytic identity is assumed here. -/
def weightedPotential (u : Fin 10 → ℝ → ℝ) (z : ℝ) : ℝ :=
  ∑ j : Fin 10, MoEnergyAmend.comparisonMass j * u j z

/-- Conditional transfer of a per-arc bound to the actual node--comparison
block. The local estimate 3/(K r_j) is an explicit unresolved smoothing premise.
The real potential values remain abstract until linked to the actual arcs. -/
theorem cross_upper_of_arcwise_smoothing
    (n : ℕ) (hn : 0 < n) (x : Fin (6*n) → ℝ)
    (u : Fin 10 → ℝ → ℝ)
    (eps : ℝ)
    (hpair : ∀ (i : Fin (6*n)) (j : Fin 10),
      FirstEnergy.probabilityPairInt (MoEnergyAmend.atomCurve n x eps)
          SecondEnergy.logKernel (Sum.inl i) (Sum.inr j) ≤
        u j ((x i)^2) + (3 / (8*(n:ℝ))) / MoEnergyAmend.comparisonRadius j) :
    8*(n:ℝ) * SecondEnergy.nodeComparisonBlock n x eps ≤
      (∑ i : Fin (6*n), weightedPotential u ((x i)^2)) + (189/40 : ℝ) := by
  let K : ℝ := 8*(n:ℝ)
  let R : ℝ := ∑ j : Fin 10,
    MoEnergyAmend.comparisonMass j / MoEnergyAmend.comparisonRadius j
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hK : 0 < K := by dsimp [K]; positivity
  have hR : R ≤ (21/10 : ℝ) := by
    dsimp [R]
    rw [H1TrialConstant.reciprocal_radius_sum]
    norm_num
  have hrow (i : Fin (6*n)) :
      (∑ j : Fin 10, MoEnergyAmend.comparisonMass j *
        FirstEnergy.probabilityPairInt (MoEnergyAmend.atomCurve n x eps)
          SecondEnergy.logKernel (Sum.inl i) (Sum.inr j)) ≤
      weightedPotential u ((x i)^2) + (3/K) * (21/10 : ℝ) := by
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 10))) =>
      mul_le_mul_of_nonneg_left (hpair i j)
        (H1TrialConstant.comparison_data_nonnegative j).1)
    have heq :
        (∑ j : Fin 10, MoEnergyAmend.comparisonMass j *
          (u j ((x i)^2) + (3/K) / MoEnergyAmend.comparisonRadius j)) =
        weightedPotential u ((x i)^2) + (3/K)*R := by
      simp only [mul_add, Finset.sum_add_distrib, weightedPotential, R,
        Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      simp only [div_eq_mul_inv]
      ring
    have hsum' :
        (∑ j : Fin 10, MoEnergyAmend.comparisonMass j *
          FirstEnergy.probabilityPairInt (MoEnergyAmend.atomCurve n x eps)
            SecondEnergy.logKernel (Sum.inl i) (Sum.inr j)) ≤
        weightedPotential u ((x i)^2) + (3/K)*R := by
      dsimp [K] at heq
      rw [heq] at hsum
      exact hsum
    have herr : (3/K)*R ≤ (3/K)*(21/10 : ℝ) :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    linarith
  have hblock :
      8*(n:ℝ) * SecondEnergy.nodeComparisonBlock n x eps =
      ∑ i : Fin (6*n), ∑ j : Fin 10,
        MoEnergyAmend.comparisonMass j *
          FirstEnergy.probabilityPairInt (MoEnergyAmend.atomCurve n x eps)
            SecondEnergy.logKernel (Sum.inl i) (Sum.inr j) := by
    unfold SecondEnergy.nodeComparisonBlock
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hne : (8*(n:ℝ)) ≠ 0 := by positivity
    field_simp [hne] <;> ring
  have htotal := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin (6*n)))) => hrow i)
  rw [hblock]
  have hbudget : (6*(n:ℝ)) * ((3/K)*(21/10 : ℝ)) = (189/40 : ℝ) := by
    dsimp [K]
    field_simp [ne_of_gt hnR]
    <;> ring
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, hbudget] using htotal

/-- The sharper per-arc estimate from circle averaging and arcsine
concentration implies the rational per-arc estimate used above.  The sharp
analytic estimate itself remains an explicit hypothesis. -/
theorem cross_upper_of_sqrt_two_arcwise_smoothing
    (n : ℕ) (hn : 0 < n) (x : Fin (6*n) → ℝ)
    (u : Fin 10 → ℝ → ℝ) (eps : ℝ)
    (hpair : ∀ (i : Fin (6*n)) (j : Fin 10),
      FirstEnergy.probabilityPairInt (MoEnergyAmend.atomCurve n x eps)
          SecondEnergy.logKernel (Sum.inl i) (Sum.inr j) ≤
        u j ((x i)^2) +
          (2 * Real.sqrt 2 / (8*(n:ℝ))) / MoEnergyAmend.comparisonRadius j) :
    8*(n:ℝ) * SecondEnergy.nodeComparisonBlock n x eps ≤
      (∑ i : Fin (6*n), weightedPotential u ((x i)^2)) + (189/40 : ℝ) := by
  apply cross_upper_of_arcwise_smoothing n hn x u eps
  intro i j
  have hsq : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hroot : 2 * Real.sqrt 2 ≤ (3 : ℝ) := by nlinarith
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hK : (0 : ℝ) ≤ 8*(n:ℝ) := by positivity
  have hr : 0 ≤ MoEnergyAmend.comparisonRadius j :=
    (H1TrialConstant.comparison_data_nonnegative j).2.le
  have hbound := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hroot hK) hr
  exact (hpair i j).trans (by linarith)

end
end KTheta.H1CrossJensenThree
