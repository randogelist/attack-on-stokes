import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_STRAIGHT_LINE_MULTIPLICATION_COUNT.«main-endpoints».NativeEndpoint_uncompiled

set_option autoImplicit false
noncomputable section

open Polynomial

namespace UniversalPrimeMonsterTheorem

example (q : ℕ) [Fact q.Prime] : StraightLineBound q := by
  intro n p hp
  exact ax06_native q (n := n) p hp

example (q : ℕ) [Fact q.Prime] {n : ℕ}
    (p : StraightLine.Program (ZMod q) n)
    (hp : 2 ≤ imageCard q p.output) :
    q - 1 ≤ (imageCard q p.output - 1) * 2 ^ p.mulCount :=
  ax06_native q (n := n) p hp

example (q : ℕ) [Fact q.Prime] {n : ℕ}
    (p : StraightLine.Program (ZMod q) n) (i : Fin n)
    (hi : 2 ≤ imageCard q (p.polynomial i)) :
    q - 1 ≤ (imageCard q (p.polynomial i) - 1) * 2 ^ p.mulCount :=
  ax06_register_bound_native q p i hi

example (q : ℕ) [Fact q.Prime] {n : ℕ}
    (p : StraightLine.Program (ZMod q) n)
    (hi : imageCard q p.output = 2) : q - 1 ≤ 2 ^ p.mulCount :=
  ax06_binary_bound_native q p hi

#check ax06_register_degree_le
#print axioms ax06_register_degree_le
#check ax06_output_degree_le
#print axioms ax06_output_degree_le
#check ax06_native
#print axioms ax06_native
#check ax06_register_bound_native
#print axioms ax06_register_bound_native
#check ax06_binary_bound_native
#print axioms ax06_binary_bound_native

end UniversalPrimeMonsterTheorem
