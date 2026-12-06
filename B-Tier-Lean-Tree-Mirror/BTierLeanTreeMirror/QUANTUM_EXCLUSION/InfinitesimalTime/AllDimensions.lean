import BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime.R3

/-!
# Infinitesimal QF time in every registered dimension and domain

The `T^3` and `R^3` endpoints are instances of one theorem for every finite
`d ≥ 2` and both registered domains. The logical passage is unconditional
relative to `QFTimeProvider`; construction of the physical provider remains
separate for each cell.
-/

open Set
set_option autoImplicit false

namespace BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime

universe u v

variable (Evolution : RegisteredCase → Type u)
variable (P : ∀ i, QFTimeProvider (Evolution i))

/-- Periodic specialization in any registered finite dimension. -/
theorem QF_INFINITESIMAL_TIME_TORUS_ANY_DIMENSION
    (d : Nat) (hd : 2 ≤ d) (x : Evolution (torusCase d hd)) :
    HasInfinitesimalQFTime (P (torusCase d hd)) x ↔
      IsStrongForPositiveTime (P (torusCase d hd)) x :=
  hasInfinitesimalQFTime_iff_isStrongForPositiveTime
    (P (torusCase d hd)) x

/-- Euclidean specialization in any registered finite dimension. -/
theorem QF_INFINITESIMAL_TIME_WHOLE_SPACE_ANY_DIMENSION
    (d : Nat) (hd : 2 ≤ d) (x : Evolution (wholeSpaceCase d hd)) :
    HasInfinitesimalQFTime (P (wholeSpaceCase d hd)) x ↔
      IsStrongForPositiveTime (P (wholeSpaceCase d hd)) x :=
  hasInfinitesimalQFTime_iff_isStrongForPositiveTime
    (P (wholeSpaceCase d hd)) x

/-- All registered dimensions and both domains simultaneously. -/
theorem QF_INFINITESIMAL_TIME_ALL_DIMENSIONS_BOTH_DOMAINS
    (x : ∀ i, Evolution i) :
    (∀ i, HasInfinitesimalQFTime (P i) (x i)) ↔
      ∀ i, IsStrongForPositiveTime (P i) (x i) := by
  constructor
  · intro h i
    exact (hasInfinitesimalQFTime_iff_isStrongForPositiveTime
      (P i) (x i)).1 (h i)
  · intro h i
    exact (hasInfinitesimalQFTime_iff_isStrongForPositiveTime
      (P i) (x i)).2 (h i)

variable (Initial : RegisteredCase → Type v)
variable [∀ i, TopologicalSpace (Evolution i)]
variable (evolution : ∀ i, Initial i → Evolution i)

/-- The robust-interior preimage identification in every registered cell. -/
theorem QF_INTERIOR_PREIMAGE_ALL_DIMENSIONS_BOTH_DOMAINS :
    ∀ i,
      qfInteriorPreimage (evolution i) (P i) =
        strongInteriorPreimage (evolution i) (P i) := by
  intro i
  exact qfInteriorPreimage_eq_strongInteriorPreimage (evolution i) (P i)

variable (B : ∀ i, QFActionBridge (Initial i) (Evolution i))

/-- Once each cell supplies its native action criterion, every abstract QE
domain is the positive-time strong preimage. -/
theorem QF_ACTION_DOMAIN_ALL_DIMENSIONS_BOTH_DOMAINS :
    ∀ i,
      regularityDomain (B i).action =
        (B i).evolution ⁻¹' positiveTimeStrongSet (B i).provider := by
  intro i
  exact actionDomain_eq_positiveTimeStrongPreimage (B i)

end BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime
