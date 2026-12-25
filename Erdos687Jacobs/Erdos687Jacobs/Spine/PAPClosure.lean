import Erdos687Jacobs.Spine.D90Attempt

namespace Erdos687Jacobs.Spine

/-- Conditional Maier–Pomerance closure from the frozen prime
arithmetic property PAP-687. PAP is the only arithmetic hypothesis;
the finite survivor, growth transfer, and parent implication are
proved in the imported spine. -/
theorem PAP687_conditional_closure
    (hPAP : PAP687) :
    Erdos687Jacobs.LeftToSolve.ERDOS687_MAIER_POMERANCE :=
  conditional_maier_pomerance_of_PAP687 hPAP

end Erdos687Jacobs.Spine
