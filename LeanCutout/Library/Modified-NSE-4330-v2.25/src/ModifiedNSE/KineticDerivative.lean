import ModifiedNSE.Kinetic
import ModifiedNSE.EnergyCancellation

/-! Differential kinetic energy balance for the finite projection of unforced NSE. -/

namespace ModifiedNSE

noncomputable section
open scoped BigOperators

/-- The projected ODE dissipates the squared kinetic norm in every dimension. -/
theorem PeriodicGalerkinTower.kineticEnergy_hasDerivWithinAt
    {d : ℕ} {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a)
    (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => kineticEnergy N (g.coeff N s))
      ((-2 * ν) * kineticDissipation N (g.coeff N t)) (Set.Ici 0) t := by
  let v := g.coeff N t
  have hderiv : HasDerivWithinAt (fun s => kineticEnergy N (g.coeff N s))
      (∑ k ∈ unitModes d N, ∑ i : Fin d,
        2 * (star (v k i) * periodicGalerkinRhs ν N v k i).re) (Set.Ici 0) t := by
    unfold kineticEnergy
    apply HasDerivWithinAt.fun_sum
    intro k hk
    apply HasDerivWithinAt.fun_sum
    intro i _
    exact SingularClosure.hasDerivWithinAt_complex_normSq (g.equation N t ht k hk i)
  have hpoint (k : Mode d) (i : Fin d) :
      2 * (star (v k i) * periodicGalerkinRhs ν N v k i).re =
        (-2 * ν) * ((2 * Real.pi) ^ 2 * (latticeSq k : ℝ) * Complex.normSq (v k i)) -
        2 * (star (v k i) * lerayMode k (transportMode N v k) i).re := by
    rw [periodicGalerkinRhs, SingularClosure.complex_viscous_pairing]
    ring
  have hzero := projectedTransport_energy_zero N v
    (g.support N t ht) (g.reality N t ht) (g.solenoidal N t ht)
  change HasDerivWithinAt (fun s => kineticEnergy N (g.coeff N s))
    ((-2 * ν) * kineticDissipation N v) (Set.Ici 0) t
  simpa only [hpoint, kineticDissipation, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hzero, mul_zero, sub_zero] using hderiv


/-- Each active coefficient is continuous on forward time by its component ODE. -/
theorem PeriodicGalerkinTower.kineticDissipation_continuousOn
    {d : ℕ} {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a) (N : ℕ) :
    ContinuousOn (fun t => kineticDissipation N (g.coeff N t)) (Set.Ici 0) := by
  unfold kineticDissipation
  apply continuousOn_finsetSum
  intro k hk
  apply continuousOn_finsetSum
  intro i _
  have hcoeff : ContinuousOn (fun t => g.coeff N t k i) (Set.Ici 0) :=
    fun t ht => (g.equation N t ht k hk i).continuousWithinAt
  have hw : Continuous (fun z : ℂ => (2 * Real.pi) ^ 2 * (latticeSq k : ℝ) * Complex.normSq z) :=
    continuous_const.mul Complex.continuous_normSq
  exact hw.comp_continuousOn' hcoeff

/-- The tower has the datum's Fourier energy on the retained modes at time zero. -/
theorem PeriodicGalerkinTower.kineticEnergy_initial_eq
    {d : ℕ} {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a) (N : ℕ) :
    kineticEnergy N (g.coeff N 0) = kineticEnergy N a := by
  unfold kineticEnergy
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro i _
  rw [g.initial N k i, if_pos hk]

end
end ModifiedNSE
