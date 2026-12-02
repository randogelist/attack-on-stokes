import ModifiedNSE.Kinetic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The two-dimensional Fourier charge interpolates between energy and dissipation. -/

set_option autoImplicit false

noncomputable section
namespace ModifiedNSE.TwoDimensional

open scoped BigOperators

private theorem weight_two (k : Mode 2) :
    frequencyWeight k = 2 * Real.pi * Real.sqrt (latticeSq k : ℝ) := by
  change (2 * Real.pi * Real.sqrt (latticeSq k : ℝ)) ^ 1 = _
  exact pow_one _

private theorem weight_two_sq (k : Mode 2) :
    frequencyWeight k ^ 2 = (2 * Real.pi) ^ 2 * (latticeSq k : ℝ) := by
  have hn : 0 ≤ latticeSq k := Finset.sum_nonneg (fun j _ => sq_nonneg (k j))
  have hr : 0 ≤ (latticeSq k : ℝ) := by exact_mod_cast hn
  rw [weight_two, mul_pow, Real.sq_sqrt hr]

/-- Finite Fourier Cauchy–Schwarz on the two-dimensional lattice. This
inequality holds for every state at the cutoff, including every Galerkin slice. -/
theorem spectralSquare_sq_le_energy_mul_dissipation (N : ℕ) (c : Coeff 2) :
    spectralSquare (unitModes 2 N) c ^ 2 ≤ kineticEnergy N c * kineticDissipation N c := by
  let mass : Mode 2 → ℝ := fun k => ∑ i : Fin 2, Complex.normSq (c k i)
  have hmass (k : Mode 2) : 0 ≤ mass k :=
    Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
  have hQ : spectralSquare (unitModes 2 N) c =
      ∑ k ∈ unitModes 2 N, frequencyWeight k * mass k := by
    simp only [spectralSquare, mass, Finset.mul_sum]
  have hD : kineticDissipation N c =
      ∑ k ∈ unitModes 2 N, frequencyWeight k ^ 2 * mass k := by
    simp only [kineticDissipation, mass, weight_two_sq, Finset.mul_sum]
  rw [hQ, hD]
  change (∑ k ∈ unitModes 2 N, frequencyWeight k * mass k) ^ 2 ≤
    (∑ k ∈ unitModes 2 N, mass k) * ∑ k ∈ unitModes 2 N, frequencyWeight k ^ 2 * mass k
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (unitModes 2 N)
  · exact fun k _ => hmass k
  · exact fun k _ => mul_nonneg (sq_nonneg _) (hmass k)
  · intro k _
    exact le_of_eq (by ring)

end ModifiedNSE.TwoDimensional
end
