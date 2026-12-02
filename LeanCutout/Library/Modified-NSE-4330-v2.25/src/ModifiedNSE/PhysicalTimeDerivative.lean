import ModifiedNSE.ForwardTimeSeries
import ModifiedNSE.FourierJetEvolution
import ModifiedNSE.PhysicalLimitVelocity

/-! Right time derivative of the physical torus velocity synthesized from the Galerkin limit. -/

set_option autoImplicit false

namespace ModifiedNSE
noncomputable section
open Set

namespace PhysicalFourierSynthesis

variable {d : ℕ}

/-- The complex Fourier sum can be differentiated at any nonnegative time, including zero. -/
theorem scalar_time_derivative {c R : ℝ → Coeff d} (hc : FourierRapid.RapidOn c)
    (hR : FourierRapid.RapidOn R)
    (hder : ∀ k i t, 0 ≤ t → HasDerivWithinAt (fun s => c s k i) (R t k i) (Ici 0) t)
    (x : Periodic.Torus d) (i : Fin d) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => scalar (fun k => c s k i) x)
      (scalar (fun k => R t k i) x) (Ici 0) t := by
  have hchar (k : Mode d) (z : ℂ) : ‖UnitAddTorus.mFourier k x * z‖ ≤ ‖z‖ := by
    have h := (UnitAddTorus.mFourier k).norm_coe_le_norm x
    rw [UnitAddTorus.mFourier_norm] at h
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg z)).trans_eq (one_mul _)
  obtain ⟨A, _, hb⟩ := FourierRapid.coefficient_majorant hR 0
  let B (k : Mode d) := A * (LatticeMoments.wienerWeight (d + 1) k)⁻¹
  unfold scalar
  refine ForwardTimeSeries.hasDerivWithinAt_tsum
    (f := fun k s => UnitAddTorus.mFourier k x * c s k i)
    (f' := fun k s => UnitAddTorus.mFourier k x * R s k i)
    (fun k s hs => (hder k i s hs).const_mul _) B
    ((FourierEvolutionLimit.inverse_weight_summable d).mul_left A) ?_ ?_ t ht
  · intro k s hs
    apply (hchar k (R s k i)).trans
    change ‖R s k i‖ ≤ A * (LatticeMoments.wienerWeight (d + 1) k)⁻¹
    have hw : LatticeMoments.wienerWeight 0 k = 1 := by
      simp only [LatticeMoments.wienerWeight, pow_zero]
    have hbound := hb s hs k i
    rw [hw, one_mul] at hbound
    exact hbound
  · intro s hs
    have h0 : Summable (fun k => ‖c s k i‖) := by
      simpa only [LatticeMoments.wienerWeight, pow_zero, one_mul] using
        FourierRapid.rapid_summable hc 0 hs i
    exact Summable.of_norm_bounded h0 (fun k => hchar k (c s k i))

end PhysicalFourierSynthesis

namespace PhysicalLimitVelocity

/-- The derivative in the physical Navier–Stokes equation is the real synthesis of
the untruncated Fourier right hand side, also at the prescribed initial field. -/
theorem derivative {d : ℕ} (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a))
    (x : Periodic.Torus d) (i : Fin d) (t : ℝ) (ht : 0 ≤ t) :
    derivWithin (fun s => velocity g s x i) (Ici 0) t =
      (PhysicalFourierSynthesis.scalar (fun k =>
        FourierEvolutionLimit.rhs (Monster.viscosity a) (GalerkinCoefficientLimit.coeff g t) k i) x).re := by
  have hR := FourierTimeJets.smoothTo_rapid (FourierJetEvolution.rhs_smoothTo (Monster.viscosity a) 0
    (FourierJetEvolution.coeff_smoothTo a ha g 0))
  have H := PhysicalFourierSynthesis.scalar_time_derivative (FourierRapid.rapid_limit a ha g) hR
    (GalerkinCoefficientLimit.evolution a ha g) x i t ht
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t H).derivWithin (uniqueDiffOn_Ici _ _ ht)

end PhysicalLimitVelocity
end
end ModifiedNSE
