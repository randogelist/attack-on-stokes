import ModifiedNSE.CoefficientCriterion
import ModifiedNSE.LatticeMoments
import ModifiedNSE.WienerConvolution

/-! A polynomial Wiener moment controls the physical cutoff charge whenever
its squared weight dominates the native homogeneous Sobolev multiplier.
A different cofinal set of cutoffs may supply the estimate on each horizon. -/
namespace PriorityBase.TransverseRegularity
open ModifiedNSE ModifiedNSE.AllDimensions Set
open scoped ENNReal
noncomputable section

variable {d : ℕ}

/-- The degree need only satisfy 2m ≥ d−1. -/
theorem frequencyWeight_le_wienerWeight_sq (m : ℕ) (hm : d - 1 ≤ 2*m) (k : Mode d) :
    frequencyWeight k ≤ (2 * Real.pi) ^ (d - 1) * (LatticeMoments.wienerWeight m k) ^ 2 := by
  let r : ℝ := ∑ j : Fin d, |(k j : ℝ)|
  have nn : 0 ≤ r := Finset.sum_nonneg fun j _ => abs_nonneg _
  have radial : Real.sqrt (latticeSq k : ℝ) ≤ r := by
    apply (Real.sqrt_le_left nn).mpr
    dsimp only [r, latticeSq]
    push_cast
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun j : Fin d => |(k j : ℝ)|) (fun j _ => abs_nonneg _)
  rw [frequencyWeight, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (Real.sqrt (latticeSq k : ℝ)) ^ (d-1) ≤ ((1+r)^m)^2
  rw [← pow_mul]
  apply (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith only [radial] : Real.sqrt (latticeSq k : ℝ) ≤ 1+r) _).trans
  exact pow_le_pow_right₀ (by linarith : 1 ≤ 1+r) (by omega)

/-- Comparison for any nonnegative majorizing weight, uniformly in N. -/
theorem spectralSquare_le_weighted_X (N : ℕ) (v : Coeff d) {w : Mode d → ℝ} {K : ℝ}
    (hw : ∀ k, 0 ≤ w k) (hK : 0 ≤ K) (major : ∀ k, frequencyWeight k ≤ K * (w k)^2) :
    spectralSquare (unitModes d N) v ≤ K * (Wiener.X N w v)^2 := by
  have term (k : Mode d) :
      (∑ i : Fin d, frequencyWeight k * Complex.normSq (v k i)) ≤
        K * (w k * Wiener.mass v k)^2 := by
    simp only [Complex.normSq_eq_norm_sq, ← Finset.mul_sum]
    have massSq : (∑ i : Fin d, ‖v k i‖^2) ≤ (Wiener.mass v k)^2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg (v k i))
    calc
      _ ≤ (K * (w k)^2) * (Wiener.mass v k)^2 :=
        mul_le_mul (major k) massSq (Finset.sum_nonneg (fun i _ => sq_nonneg _))
          (mul_nonneg hK (sq_nonneg _))
      _ = _ := by ring
  calc
    _ ≤ ∑ k ∈ unitModes d N, K * (w k * Wiener.mass v k)^2 := Finset.sum_le_sum fun k _ => term k
    _ = K * ∑ k ∈ unitModes d N, (w k * Wiener.mass v k)^2 := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => mul_nonneg (hw k) (Wiener.mass_nonneg _ _)) hK

/-- A cofinal, time-uniform bound on a sufficient Wiener moment gives the
native squared Sobolev peak bound on this same horizon. -/
theorem cofinalPeakBound_of_X (c : Family d) (H : ℝ) (m : ℕ) (hm : d-1 ≤ 2*m)
    (bounds : ∃ B : ℝ, ∀ n : ℕ, ∃ N ≥ n, ∀ t ∈ Icc 0 H,
      Wiener.X N (LatticeMoments.wienerWeight m) (c N t) ≤ B) :
    CofinalPeakBound (unitModes d) c H := by
  obtain ⟨B,hB⟩ := bounds
  let w : Mode d → ℝ := LatticeMoments.wienerWeight m
  have hw (k : Mode d) : 0 ≤ w k := LatticeMoments.weight_nonneg m k
  refine ⟨(2 * Real.pi)^(d-1) * B^2, ?_⟩
  intro n
  obtain ⟨N,hN,bound⟩ := hB n
  refine ⟨N,hN,fun t ht hH => ?_⟩
  apply (spectralSquare_le_weighted_X N (c N t) hw (by positivity)
    (frequencyWeight_le_wienerWeight_sq m hm)).trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Wiener.X_nonneg N w _ hw) (bound t ⟨ht,hH⟩) 2) (by positivity)

/-- The native normalized Fourier test also holds for a tower without
assuming its maximal front or a cutoff approximation. -/
theorem fourierFinite_of_cofinal_X {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a)
    (m : ℕ) (hm : d-1 ≤ 2*m) (bounds : ∀ h : ℕ, ∃ B : ℝ, ∀ n : ℕ, ∃ N ≥ n,
      ∀ t ∈ Icc 0 ((h : ℝ)+1), Wiener.X N (LatticeMoments.wienerWeight m) (g.coeff N t) ≤ B) :
    Periodic.FourierFinite g := by
  intro h
  have cap := (cofinalPeakBound_iff_liminf_lt_top (modes := unitModes d) (c := g.coeff) _).mp
    (cofinalPeakBound_of_X g.coeff _ m hm (bounds h))
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top cap

/-- A maximal front satisfying the native estimates and approximation is
global once the degree-d Wiener bound holds on arbitrarily large cutoffs of
every integer horizon. The cutoff subsequence can depend on that horizon. -/
theorem regular_of_cofinal_X {ν : ℝ} {a : PeriodicDatum d} (p : PeriodicInputs ν a)
    (bounds : ∀ h : ℕ, ∃ B : ℝ, ∀ n : ℕ, ∃ N ≥ n, ∀ t ∈ Icc 0 ((h : ℝ)+1),
      Wiener.X N (LatticeMoments.wienerWeight d) (p.tower.coeff N t) ≤ B) :
    Periodic.Regular ν a.val := by
  apply (CoefficientCriterion.regular_iff_bounded_coefficients p).mpr
  intro h
  exact (CoefficientCriterion.boundedOn_iff _ _ _).mpr
    (cofinalPeakBound_of_X p.tower.coeff _ d (by omega) (bounds h))

end
end PriorityBase.TransverseRegularity
