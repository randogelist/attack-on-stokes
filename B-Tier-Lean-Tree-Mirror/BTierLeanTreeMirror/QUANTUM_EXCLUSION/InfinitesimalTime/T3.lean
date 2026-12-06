import BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime.Core

/-!
# Infinitesimal QF time on `T^3`

This file is the first registered specialization of the domain-free zero-germ
theorem. It adds no analytical input beyond the explicit provider interface.
-/

open Set
set_option autoImplicit false

namespace BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime

universe u v

variable (Evolution : RegisteredCase → Type u)
variable (P : ∀ i, QFTimeProvider (Evolution i))

/-- On the registered `T^3` trajectory type, infinitesimal QF onset is exactly
positive-time strong evolution. -/
theorem QF_INFINITESIMAL_TIME_T3
    (x : Evolution torus3Case) :
    HasInfinitesimalQFTime (P torus3Case) x ↔
      IsStrongForPositiveTime (P torus3Case) x :=
  hasInfinitesimalQFTime_iff_isStrongForPositiveTime (P torus3Case) x

/-- The preimage of the robust QF interior on `T^3` is the preimage of the
robust strong-evolution interior. -/
theorem QF_INTERIOR_PREIMAGE_T3
    {Initial : Type v} [TopologicalSpace (Evolution torus3Case)]
    (evolution : Initial → Evolution torus3Case) :
    qfInteriorPreimage evolution (P torus3Case) =
      strongInteriorPreimage evolution (P torus3Case) :=
  qfInteriorPreimage_eq_strongInteriorPreimage evolution (P torus3Case)

/-- With the explicit native action bridge, the `T^3` QE domain is the
positive-time strong preimage. -/
theorem QF_ACTION_DOMAIN_T3
    {Initial : Type v}
    (B : QFActionBridge Initial (Evolution torus3Case)) :
    regularityDomain B.action =
      B.evolution ⁻¹' positiveTimeStrongSet B.provider :=
  actionDomain_eq_positiveTimeStrongPreimage B

end BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime
