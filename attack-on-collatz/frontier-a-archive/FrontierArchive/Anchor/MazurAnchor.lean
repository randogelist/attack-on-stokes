import FrontierArchive.Anchor.MazurDetails

namespace MazurAnchor

/-- Public Mazur predecessor-density anchor for the MAOZUR chain. -/
theorem MAZUR_PREDECESSOR_DENSITY :
    CollatzDensity.PredecessorDensity :=
  MazurDetails.MAZUR_2026_PREDECESSOR_DENSITY

#print axioms MAZUR_PREDECESSOR_DENSITY

end MazurAnchor
