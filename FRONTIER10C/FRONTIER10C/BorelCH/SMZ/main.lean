import FRONTIER10C.BorelCH.SMZ.Spine.Sierpinski

namespace FRONTIER10C.BorelCH.SMZ

set_option autoImplicit false

/-- T06 combines the r3 equivalence with the Sierpiński implication. -/
theorem main : T06_Chain :=
  chain_of_sierpinski sierpinski

/-- T05 is the final implication in the frozen chain. -/
theorem isometryCounterexample : T05_IsometryCounterexample :=
  main.2.2

end FRONTIER10C.BorelCH.SMZ
