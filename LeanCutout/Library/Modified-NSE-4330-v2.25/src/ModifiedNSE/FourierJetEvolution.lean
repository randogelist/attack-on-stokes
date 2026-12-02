import ModifiedNSE.FourierJetMultipliers
import ModifiedNSE.FourierTimeLimit

/-! Smoothness at every temporal order of the untruncated Fourier trajectory. -/
set_option autoImplicit false

namespace ModifiedNSE.FourierJetEvolution
noncomputable section

open FourierTimeJets

variable {d : ℕ}

theorem rhs_smoothTo (ν : ℝ) (n : ℕ) {x : ℝ → Coeff d} (hx : SmoothTo n x) :
    SmoothTo n (fun t => FourierEvolutionLimit.rhs ν (x t)) := by
  have hD := smoothTo_diffusive ν n hx
  have hP := smoothTo_neg n (smoothTo_leray n (smoothTo_bilinear n hx hx))
  let D : ℝ → Coeff d := fun t k i =>
    -((ν * (2 * Real.pi) ^ 2 * (latticeSq k : ℝ) : ℝ) : ℂ) * x t k i
  let P : ℝ → Coeff d := fun t k => lerayMode k (FourierRapid.bilinearTransport (x t) (x t) k)
  have heq : (fun t => FourierEvolutionLimit.rhs ν (x t)) = D + -P := by
    funext t k i
    change D t k i - P t k i = D t k i + -(P t k i)
    exact sub_eq_add_neg _ _
  rw [heq]
  exact smoothTo_add n hD hP

/-- The all-order Fourier moment bounds and the genuine coefficient ODE together
propagate all temporal jets with all polynomial spatial bounds along the same trajectory. -/
theorem coeff_smoothTo (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a))
    (n : ℕ) : SmoothTo n (GalerkinCoefficientLimit.coeff g) := by
  induction n with
  | zero =>
      refine ⟨FourierRapid.rapid_limit a ha g,?_⟩
      intro k i
      obtain ⟨K,hK⟩ := GalerkinCoefficientLimit.lipschitz_of_large a ha (Monster.viscosity_pos a).le
        (Monster.threshold_le_viscosity a) g k
      exact (hK i).continuousOn
  | succ n ih =>
      exact ⟨FourierRapid.rapid_limit a ha g,_,rhs_smoothTo (Monster.viscosity a) n ih,
        GalerkinCoefficientLimit.evolution a ha g⟩

end
end ModifiedNSE.FourierJetEvolution
