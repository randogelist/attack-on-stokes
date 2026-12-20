import FRONTIER_WITNESS.Spine.PrimesData
import Mathlib.Tactic.FinCases
import FRONTIER_WITNESS.Spine.PrimesBlock0
import FRONTIER_WITNESS.Spine.PrimesBlock1
import FRONTIER_WITNESS.Spine.PrimesBlock2
import FRONTIER_WITNESS.Spine.PrimesBlock3

/-! The 16 specified integers are roots in the chosen progression, each
with its least Mersenne divisor strictly above 1024 times the exponent. -/

namespace FrontierWitness
open PrimeSeedAdmissibility PrimeCertificate

theorem nodes_arithmetic (j : Fin 16) :
    IsPrimeRoot (nodes j) ∧ nodes j ≡ 1 [MOD 18480 ^ 2] ∧
      1024 * nodes j < primeStep (nodes j) := by
  fin_cases j
  · exact node00
  · exact node01
  · exact node02
  · exact node03
  · exact node04
  · exact node05
  · exact node06
  · exact node07
  · exact node08
  · exact node09
  · exact node10
  · exact node11
  · exact node12
  · exact node13
  · exact node14
  · exact node15

end FrontierWitness
