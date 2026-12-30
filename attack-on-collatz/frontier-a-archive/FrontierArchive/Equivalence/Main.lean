import FrontierArchive.Anchor.FrontierAEquivalenceCore

namespace CollatzFrontierA

open CollatzFrontierAEquivalence

/-- Public exact reduction of FRONTIER A to vanishing bad-mass liminf. -/
theorem FRONTIER_A_IFF_BAD_MASS_LIMINF_ZERO
    {a : ℕ → ℕ → Mass}
    {badMass : ℕ → Mass}
    (hRestart : RestartSupremumIdentity a badMass)
    (hTao : FixedDepthZero a) :
    FrontierA a ↔ Filter.liminf badMass Filter.atTop = 0 :=
  frontierA_iff_badMass_liminf_zero hRestart hTao

/-- Public easy direction: Collatz implies FRONTIER A. -/
theorem COLLATZ_IMPLIES_FRONTIER_A
    {Collatz : Prop}
    {a : ℕ → ℕ → Mass}
    {badMass : ℕ → Mass}
    (hRestart : RestartSupremumIdentity a badMass)
    (hCollatzMass : CollatzIffZeroBadMass Collatz badMass) :
    Collatz → FrontierA a :=
  collatz_implies_frontierA hRestart hCollatzMass

/-- Public closure direction: FRONTIER A implies Collatz. -/
theorem FRONTIER_A_IMPLIES_COLLATZ
    {Collatz : Prop}
    {a : ℕ → ℕ → Mass}
    {badMass : ℕ → Mass}
    (hRestart : RestartSupremumIdentity a badMass)
    (hTao : FixedDepthZero a)
    (hMazur : MazurBadMassRigidity Collatz badMass) :
    FrontierA a → Collatz :=
  frontierA_implies_collatz hRestart hTao hMazur

/--
Public current-project equivalence.
No premise in this theorem is hidden: Tao and Mazur enter as explicit hypotheses.
-/
theorem COLLATZ_IFF_FRONTIER_A
    {Collatz : Prop}
    {a : ℕ → ℕ → Mass}
    {badMass : ℕ → Mass}
    (hRestart : RestartSupremumIdentity a badMass)
    (hTao : FixedDepthZero a)
    (hMazur : MazurBadMassRigidity Collatz badMass)
    (hCollatzMass : CollatzIffZeroBadMass Collatz badMass) :
    Collatz ↔ FrontierA a :=
  collatz_iff_frontierA hRestart hTao hMazur hCollatzMass

#print axioms FRONTIER_A_IFF_BAD_MASS_LIMINF_ZERO
#print axioms COLLATZ_IMPLIES_FRONTIER_A
#print axioms FRONTIER_A_IMPLIES_COLLATZ
#print axioms COLLATZ_IFF_FRONTIER_A

end CollatzFrontierA
