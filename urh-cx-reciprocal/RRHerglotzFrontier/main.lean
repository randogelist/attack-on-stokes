import RRHerglotzFrontier.Spine.Geometry
import RRHerglotzFrontier.Spine.Lift
import RRHerglotzFrontier.Spine.Control

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace URHConditional.RRHerglotzFrontier

/- Joint E09 + E10 work target. This first layer proves the selection
and rational energy subgoals. The final estimates are separate obligations. -/
theorem finite_layer (L : Input) (m : ℕ) (he : eligible L m) :
    (chosen L m).card ≤ 2 * degreeCount L m * (1 + Nat.log 2 (m+2)) ∧
    (∀ z : Node L m → ℚ, score L m z = certEnergy L m (liftVec L m z)) ∧
    (Check L m → ∀ x : Fin m → ℝ, 0 ≤ approxQuad L m x + (tau m : ℝ) * normSq x) :=
  ⟨(selection L m he).2.2.2.1, score_lift L m, cert_nonneg_real L m⟩

#print axioms selection
#print axioms score_lift
#print axioms cert_nonneg_real
#print axioms controlled
#print axioms raw_rounding
#print axioms mixed_of_negative
#print axioms rejects
#print axioms finite_layer

end URHConditional.RRHerglotzFrontier
end
