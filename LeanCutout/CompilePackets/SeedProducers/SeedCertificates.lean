import SeedCertificates.R3
import SeedCertificates.Periodic
import Spine.Bridges.M9_4

namespace AttackOnStokes.Bridges.M9_4

/-- Both pinned singular seeds at their common positive viscosity, with the
original forcing and the competitor class belonging to each domain. -/
theorem pinnedConclusion :
    conclusion (fromSeedAdapters M9_4T.receivingContext M9_4R.receivingContext) :=
  conclusionOfSeedAdapters M9_4T.pinnedConclusion M9_4R.pinnedConclusion

#print axioms pinnedConclusion
end AttackOnStokes.Bridges.M9_4
