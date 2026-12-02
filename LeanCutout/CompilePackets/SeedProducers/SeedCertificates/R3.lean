import Spine.Bridges.M9_4R
import NavierStokes.R3.Theorem

namespace AttackOnStokes.Bridges.M9_4R

/-- The selected whole-space witness retains its initial rest and integrated dissipation. -/
theorem pinnedProducer : ProducerStatement := by
  intro ν hν
  obtain ⟨u, p, f, K, hc, hn, hr⟩ := NavierStokesR3.theorem_1_1_with_initial_rest ν hν
  exact ⟨u, p, f, K, hc, hn, hr, (NavierStokesR3.CompactEnergy.candidate_energy_estimates hν hc).2.1⟩

theorem pinnedConclusion : conclusion receivingContext := nativeConclusionOfProducer pinnedProducer

#print axioms pinnedConclusion
end AttackOnStokes.Bridges.M9_4R
