import Spine.Bridges.CH01_DATA
import SingularClosure.NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL

/-! Native realization of the CH01-DATA extraction on the unit three-torus. -/

namespace AttackOnStokes.Bridges.CH01_DATA

open SingularClosure MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

abbrev SigmaDatum := {a : CriticalSobolev 1 // CriticalSigmaZero a}

abbrev SourceSolution (ν : ℝ) := Σ a : SigmaDatum, CriticalRegularSolution ν a.1

/-- Finite restrictions of the two source budgets use the same flow and its
physical homogeneous Fourier coordinates. -/
def nativeContext (ν : ℝ) : Context SigmaDatum (SourceSolution ν) where
  nu := ν
  nonlinear := criticalNonlinearConstant
  transport := criticalTransportConstant
  size a := ‖a.1‖
  trace u := ⟨u.2.critical 0, by rw [u.2.initial]; exact u.1.2⟩
  physical u := PositiveSmoothNSE ν u.2.flow.velocity u.2.flow.pressure
  lerayHopf u := CriticalLerayHopf ν (criticalInitialPhysicalL2 u.1.1)
    u.2.lerayVelocity u.2.lerayGradient ∧ u.2.lerayHopfUnique
  projected u := ∀ t : ℝ, 0 < t →
    SpectralMeanZero (u.2.flow.state 0 t).val ∧
    criticalCoeff 3 (u.2.flow.threeHalfState t) = datumFourierCoeff (u.2.flow.velocity t) ∧
    criticalCoeff (-1) (u.2.flow.negativeHalfDerivative t) =
      datumFourierCoeff (timeDerivative u.2.flow.velocity t) ∧
    criticalCoeff (-1) (u.2.flow.negativeHalfDerivative t) =
      fullFourierRhs ν (u.2.flow.state 0 t) ∧
    HasDerivWithinAt (u.2.flow.state 0) (fourierSobolevRhs ν 0 (u.2.flow.state 2 t)) (Ioi 0) t
  diss T u := ∫ t in Ioc (0 : ℝ) T, ‖u.2.flow.threeHalfState t‖ ^ 2
  timeDerivative T u := ∫ t in Ioc (0 : ℝ) T, ‖u.2.flow.negativeHalfDerivative t‖ ^ 2
  strongTrace u a := ContinuousOn u.2.critical (Ici 0) ∧
    Tendsto u.2.critical (𝓝[≥] (0 : ℝ)) (𝓝 a.1)
  sourceFor a u := u.1 = a ∧ MemLp u.2.flow.threeHalfState 2 (volume.restrict (Ioi (0 : ℝ))) ∧
    MemLp u.2.flow.negativeHalfDerivative 2 (volume.restrict (Ioi (0 : ℝ))) ∧
    MemLp (fun t => criticalSpatialNorm 6 (u.2.flow.velocity t)) 4 (volume.restrict (Ioi (0 : ℝ)))

private theorem finite_budget {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {B : ℝ}
    (hm : MemLp f 2 (volume.restrict (Ioi 0)))
    (hb : (∫ t in Ioi (0 : ℝ), ‖f t‖ ^ 2) ≤ B) (T : ℝ) :
    (∫ t in Ioc (0 : ℝ) T, ‖f t‖ ^ 2) ≤ B := by
  apply le_trans _ hb
  apply setIntegral_mono_set
  · exact (memLp_two_iff_integrable_sq_norm hm.1).mp hm
  · exact Filter.Eventually.of_forall fun _ => sq_nonneg _
  · exact Filter.Eventually.of_forall fun _ h => h.1

theorem native_conclusion (ν : ℝ) (hν : 0 < ν) : conclusion (nativeContext ν) := by
  intro a ha
  obtain ⟨_, U, hLH, huniq, hphys, ⟨hW, hD⟩, ⟨hV, hDt⟩, hL6, _⟩ :=
    NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL ν hν a.1 a.2 ha
  refine ⟨⟨a, U⟩, ⟨rfl, hW, hV, hL6⟩, Subtype.ext U.initial, hphys, ⟨hLH, huniq⟩,
    ⟨U.continuous, ?_⟩, ?_, ?_⟩
  · have hc : ContinuousWithinAt U.critical (Ici 0) 0 := U.continuous.continuousWithinAt (by simp)
    simpa only [U.initial] using hc.tendsto
  · intro t ht
    exact ⟨U.flow.mean_zero t ht, U.flow.threeHalfState_physical_coeff t ht,
      U.flow.negativeHalfDerivative_coeff t ht,
      (U.flow.negativeHalfDerivative_coeff t ht).trans (U.flow.timeDerivative_fourierCoeff t ht),
      U.flow.derivative 0 t ht⟩
  · intro T _
    exact ⟨finite_budget hW hD T, finite_budget hV hDt T⟩

#print axioms native_conclusion

end
end AttackOnStokes.Bridges.CH01_DATA
