import BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime.T3

/-!
# Infinitesimal QF time on `R^3`

This is the Euclidean three-dimensional specialization. It deliberately uses
the same domain-free theorem as `T^3`; any whole-space PDE continuation or
tail estimate remains an explicit native provider obligation.
-/

open Set
set_option autoImplicit false

namespace BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime

universe u v

variable (Evolution : RegisteredCase → Type u)
variable (P : ∀ i, QFTimeProvider (Evolution i))

/-- On the registered `R^3` trajectory type, infinitesimal QF onset is exactly
positive-time strong evolution. -/
theorem QF_INFINITESIMAL_TIME_R3
    (x : Evolution wholeSpace3Case) :
    HasInfinitesimalQFTime (P wholeSpace3Case) x ↔
      IsStrongForPositiveTime (P wholeSpace3Case) x :=
  hasInfinitesimalQFTime_iff_isStrongForPositiveTime (P wholeSpace3Case) x

/-- Robust-interior preimage identification on `R^3`. -/
theorem QF_INTERIOR_PREIMAGE_R3
    {Initial : Type v} [TopologicalSpace (Evolution wholeSpace3Case)]
    (evolution : Initial → Evolution wholeSpace3Case) :
    qfInteriorPreimage evolution (P wholeSpace3Case) =
      strongInteriorPreimage evolution (P wholeSpace3Case) :=
  qfInteriorPreimage_eq_strongInteriorPreimage evolution (P wholeSpace3Case)

/-- With the explicit native action bridge, the `R^3` QE domain is the
positive-time strong preimage. -/
theorem QF_ACTION_DOMAIN_R3
    {Initial : Type v}
    (B : QFActionBridge Initial (Evolution wholeSpace3Case)) :
    regularityDomain B.action =
      B.evolution ⁻¹' positiveTimeStrongSet B.provider :=
  actionDomain_eq_positiveTimeStrongPreimage B

end BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime
