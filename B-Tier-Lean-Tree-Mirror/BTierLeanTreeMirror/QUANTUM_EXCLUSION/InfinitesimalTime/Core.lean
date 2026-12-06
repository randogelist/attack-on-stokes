import Mathlib.Data.Real.Basic
import Mathlib.Topology.Basic
import BTierLeanTreeMirror.MMSM.Common
import BTierLeanTreeMirror.QUANTUM_EXCLUSION.Core

/-!
# Infinitesimal QF time

This module separates the formal zero-time-germ argument from every analytical
Navier--Stokes provider.

A provider records two exact interfaces:

* a QF certificate from time `τ` is sound for strong evolution at every later
  time;
* strong evolution from a positive time `τ` is complete for QF certification
  from `τ`.

Under precisely those hypotheses, QF certification from every positive
`ε` is equivalent to strong evolution at every positive time. The theorem is
independent of spatial domain and dimension. Later modules expose registered
`T^3`, `R^3`, and all-cell endpoints and connect the common set to the existing
QUANTUM_EXCLUSION receivers.
-/

open Set
set_option autoImplicit false

namespace BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime

universe u v

/-- The registered dimension/domain cell. -/
abbrev RegisteredCase := BTierLeanTreeMirror.MMSM.Case

/-- Build one registered cell from a finite dimension `d ≥ 2` and a domain. -/
def registeredCase (d : Nat) (hd : 2 ≤ d)
    (Ω : BTierLeanTreeMirror.MMSM.Domain) : RegisteredCase :=
  (⟨d, hd⟩, Ω)

/-- The periodic cell in dimension `d`. -/
def torusCase (d : Nat) (hd : 2 ≤ d) : RegisteredCase :=
  registeredCase d hd BTierLeanTreeMirror.MMSM.Domain.torus

/-- The Euclidean cell in dimension `d`. -/
def wholeSpaceCase (d : Nat) (hd : 2 ≤ d) : RegisteredCase :=
  registeredCase d hd BTierLeanTreeMirror.MMSM.Domain.wholeSpace

/-- The registered three-dimensional torus cell. -/
def torus3Case : RegisteredCase :=
  torusCase 3 (by decide)

/-- The registered three-dimensional whole-space cell. -/
def wholeSpace3Case : RegisteredCase :=
  wholeSpaceCase 3 (by decide)

/-- Abstract QF onset/strong-evolution interface.

`certifiedFrom x τ` means that `x` has a QF certificate whose strong-evolution
onset is `τ`. The provider boundary is deliberately explicit: this structure
does not manufacture a PDE continuation criterion. -/
structure QFTimeProvider (E : Type u) where
  strongAt : E → ℝ → Prop
  certifiedFrom : E → ℝ → Prop
  sound : ∀ x τ, certifiedFrom x τ → ∀ t, τ ≤ t → strongAt x t
  complete :
    ∀ x τ, 0 < τ → (∀ t, τ ≤ t → strongAt x t) → certifiedFrom x τ

/-- QF onset is infinitesimal in standard analysis: every positive time is an
admissible onset. -/
def HasInfinitesimalQFTime {E : Type u} (P : QFTimeProvider E) (x : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → P.certifiedFrom x ε

/-- Strong evolution at every strictly positive time. -/
def IsStrongForPositiveTime {E : Type u} (P : QFTimeProvider E) (x : E) : Prop :=
  ∀ t : ℝ, 0 < t → P.strongAt x t

/-- The domain-free zero-germ theorem. -/
theorem hasInfinitesimalQFTime_iff_isStrongForPositiveTime
    {E : Type u} (P : QFTimeProvider E) (x : E) :
    HasInfinitesimalQFTime P x ↔ IsStrongForPositiveTime P x := by
  constructor
  · intro h t ht
    exact P.sound x t (h t ht) t le_rfl
  · intro h ε hε
    apply P.complete x ε hε
    intro t hεt
    exact h t (lt_of_lt_of_le hε hεt)

/-- The infinitesimal-QF trajectory set. -/
def infinitesimalQFSet {E : Type u} (P : QFTimeProvider E) : Set E :=
  {x | HasInfinitesimalQFTime P x}

/-- The positive-time strong trajectory set. -/
def positiveTimeStrongSet {E : Type u} (P : QFTimeProvider E) : Set E :=
  {x | IsStrongForPositiveTime P x}

@[simp] theorem mem_infinitesimalQFSet_iff
    {E : Type u} (P : QFTimeProvider E) (x : E) :
    x ∈ infinitesimalQFSet P ↔ HasInfinitesimalQFTime P x := Iff.rfl

@[simp] theorem mem_positiveTimeStrongSet_iff
    {E : Type u} (P : QFTimeProvider E) (x : E) :
    x ∈ positiveTimeStrongSet P ↔ IsStrongForPositiveTime P x := Iff.rfl

/-- The QF zero germ and the positive-time strong sector are the same set. -/
theorem infinitesimalQFSet_eq_positiveTimeStrongSet
    {E : Type u} (P : QFTimeProvider E) :
    infinitesimalQFSet P = positiveTimeStrongSet P := by
  ext x
  simpa only [mem_infinitesimalQFSet_iff, mem_positiveTimeStrongSet_iff] using
    hasInfinitesimalQFTime_iff_isStrongForPositiveTime P x

/-- Initial data whose selected evolution lies in the interior of the
infinitesimal-QF trajectory sector. The topology is on trajectories; no
continuity of the evolution map is silently assumed. -/
def qfInteriorPreimage {D : Type u} {E : Type v} [TopologicalSpace E]
    (evolution : D → E) (P : QFTimeProvider E) : Set D :=
  evolution ⁻¹' interior (infinitesimalQFSet P)

/-- Initial data whose selected evolution lies in the interior of the
positive-time strong sector. -/
def strongInteriorPreimage {D : Type u} {E : Type v} [TopologicalSpace E]
    (evolution : D → E) (P : QFTimeProvider E) : Set D :=
  evolution ⁻¹' interior (positiveTimeStrongSet P)

/-- Taking the preimage of the robust interior preserves the zero-germ
identification. -/
theorem qfInteriorPreimage_eq_strongInteriorPreimage
    {D : Type u} {E : Type v} [TopologicalSpace E]
    (evolution : D → E) (P : QFTimeProvider E) :
    qfInteriorPreimage evolution P = strongInteriorPreimage evolution P := by
  unfold qfInteriorPreimage strongInteriorPreimage
  rw [infinitesimalQFSet_eq_positiveTimeStrongSet]

/-- Explicit analytical bridge from the existing finite-horizon action domain
to the infinitesimal-QF trajectory sector. `actionCriterion` is the native PDE
obligation; the structure does not prove it. -/
structure QFActionBridge (D : Type u) (E : Type v) where
  evolution : D → E
  action : ActionProfile D
  provider : QFTimeProvider E
  actionCriterion :
    ∀ a, a ∈ regularityDomain action ↔
      HasInfinitesimalQFTime provider (evolution a)

/-- Once a native action criterion is supplied, the abstract QE domain is the
preimage of the infinitesimal-QF trajectory set. -/
theorem actionDomain_eq_infinitesimalQFPreimage
    {D : Type u} {E : Type v} (B : QFActionBridge D E) :
    regularityDomain B.action = B.evolution ⁻¹' infinitesimalQFSet B.provider := by
  ext a
  change (a ∈ regularityDomain B.action) ↔
    HasInfinitesimalQFTime B.provider (B.evolution a)
  exact B.actionCriterion a

/-- Hence the same QE domain is the preimage of positive-time strong
evolution. -/
theorem actionDomain_eq_positiveTimeStrongPreimage
    {D : Type u} {E : Type v} (B : QFActionBridge D E) :
    regularityDomain B.action =
      B.evolution ⁻¹' positiveTimeStrongSet B.provider := by
  calc
    regularityDomain B.action =
        B.evolution ⁻¹' infinitesimalQFSet B.provider :=
      actionDomain_eq_infinitesimalQFPreimage B
    _ = B.evolution ⁻¹' positiveTimeStrongSet B.provider := by
      rw [infinitesimalQFSet_eq_positiveTimeStrongSet]

end BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime
