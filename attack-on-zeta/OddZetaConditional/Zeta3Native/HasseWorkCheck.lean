import OddZetaConditional.Zeta3Native.NativeWorkCheck

/-!
# Assigned-worker audit of the native Hasse coefficient bridge

The existing native target checks the complete selected receiver and its axiom
boundary. This additional target checks the actual integer Hasse polynomial,
its equality with the retained Rodrigues expression, and the downstream
denominator-cleared integer form obtained from the rebuilt coefficient proof.
Execution is restricted to the assigned native E: worker.
-/

set_option autoImplicit false
noncomputable section

#check Zeta3Native.IntegerRodrigues.map_hasseDeriv_intCast
#check Zeta3Native.IntegerRodrigues.hasseDeriv_eq_normalized_iterate
#check Zeta3Native.IntegerRodrigues.integerPolynomial_natDegree_le
#check Zeta3Native.IntegerRodrigues.integerPolynomial_map
#check Zeta3Native.IntegerRodrigues.realRodrigues_eq_sum
#check Zeta3Beukers.shiftedLegendre_eq_int_poly
#check Zeta3Beukers.linear_int
#check Zeta3Native.beukersEndpoints

namespace Zeta3Native.HasseWorkCheck

/-- Exercise the concrete retained-form adapter after the coefficient proof is replaced. -/
theorem clearedForm_integer_linear (n : ℕ) :
    ∃ A B : ℤ, NativeReceiver.clearedForm n =
      (A : ℝ) * zetaThree + (B : ℝ) :=
  NativeReceiver.clearedForm_integer_linear beukersEndpoints n

end Zeta3Native.HasseWorkCheck

#print axioms Zeta3Native.IntegerRodrigues.map_hasseDeriv_intCast
#print axioms Zeta3Native.IntegerRodrigues.hasseDeriv_eq_normalized_iterate
#print axioms Zeta3Native.IntegerRodrigues.integerPolynomial_natDegree_le
#print axioms Zeta3Native.IntegerRodrigues.integerPolynomial_map
#print axioms Zeta3Native.IntegerRodrigues.realRodrigues_eq_sum
#print axioms Zeta3Beukers.shiftedLegendre_eq_int_poly
#print axioms Zeta3Beukers.linear_int
#print axioms Zeta3Native.HasseWorkCheck.clearedForm_integer_linear

open Lean

run_cmd Elab.Command.liftCoreM do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name :=
    #[``Zeta3Native.IntegerRodrigues.map_hasseDeriv_intCast,
      ``Zeta3Native.IntegerRodrigues.hasseDeriv_eq_normalized_iterate,
      ``Zeta3Native.IntegerRodrigues.integerPolynomial_natDegree_le,
      ``Zeta3Native.IntegerRodrigues.integerPolynomial_map,
      ``Zeta3Native.IntegerRodrigues.realRodrigues_eq_sum,
      ``Zeta3Beukers.shiftedLegendre_eq_int_poly,
      ``Zeta3Beukers.linear_int,
      ``Zeta3Native.HasseWorkCheck.clearedForm_integer_linear]
  for target in targets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(standard.contains ax))
    unless extra.isEmpty do
      throwError m!"ZETA3_HASSE_UNEXPECTED_AXIOMS {target}: {extra.toList}"
  logInfo "ZETA3_NATIVE_HASSE_COEFFICIENT_CHECK_COMPLETE"
