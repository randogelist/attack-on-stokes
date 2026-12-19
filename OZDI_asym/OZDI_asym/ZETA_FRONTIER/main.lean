import OZDI_asym.ZETA_FRONTIER.Spine.Scalars

/-!
# ZETA_FRONTIER

The even translates of the Riemann zeta function are differentially
algebraically independent over ℂ(s). We state this as ordinary algebraic
independence of the full family of derivatives, as germs on right
half-planes. Any meromorphic identity would hold on such a half-plane.

The argument samples a putative identity at s = 2r + 3. It makes no
claim of algebraic independence after fixing a single numerical s.
-/

noncomputable section

namespace Secondgen.Admission

open OZDIAsym.ZetaFrontier

/-- All shifts and all ordinary complex derivatives, jointly over ℂ(s). -/
theorem ZETA_FRONTIER :
    AlgebraicIndependent (RatFunc ℂ)
      (fun i : ℕ × ℕ => toGerm (fun s : ℂ =>
        iteratedDeriv i.2 riemannZeta (s + 2 * (i.1 : ℂ)))) :=
  OZDIAsym.ZetaFrontier.independent

#print axioms OZDIAsym.ZetaFrontier.rationalMap_X
#print axioms ZETA_FRONTIER

end Secondgen.Admission

end
