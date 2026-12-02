import ModifiedNSE.Dynamics

/-! Kinetic energy and viscous dissipation in Fourier coefficients on the unit torus. -/

namespace ModifiedNSE

noncomputable section
open scoped BigOperators

/-- The squared kinetic norm on the active Fourier modes. -/
def kineticEnergy {d : ℕ} (N : ℕ) (v : Coeff d) : ℝ :=
  ∑ k ∈ unitModes d N, ∑ i : Fin d, Complex.normSq (v k i)

/-- The squared gradient norm on the active modes, without the viscosity factor. -/
def kineticDissipation {d : ℕ} (N : ℕ) (v : Coeff d) : ℝ :=
  ∑ k ∈ unitModes d N, ∑ i : Fin d,
    (2 * Real.pi) ^ 2 * (latticeSq k : ℝ) * Complex.normSq (v k i)

theorem kineticEnergy_nonneg {d : ℕ} (N : ℕ) (v : Coeff d) :
    0 ≤ kineticEnergy N v :=
  Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _

theorem kineticDissipation_nonneg {d : ℕ} (N : ℕ) (v : Coeff d) :
    0 ≤ kineticDissipation N v := by
  unfold kineticDissipation
  apply Finset.sum_nonneg
  intro k _
  have hz : 0 ≤ latticeSq k := Finset.sum_nonneg (fun i _ => sq_nonneg (k i))
  have hr : 0 ≤ (latticeSq k : ℝ) := by exact_mod_cast hz
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (sq_nonneg _) hr) (Complex.normSq_nonneg _)

end
end ModifiedNSE
