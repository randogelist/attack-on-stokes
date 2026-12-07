import BTierLeanTreeMirror.QUANTUM_EXCLUSION.Core

/-!
# BOUNDED_TURING_COMPLEXITY: finite-horizon witness extraction

This is a generic receiving spine, not a native development of Turing
reducibility, computable analysis, or the NSE local theory. A provider must
realize the core by actual 0'-computable smooth names, realize the low-name
predicate by the Low Basis Theorem, and prove the finite-horizon criterion.

The logical spine works with a partial coding relation, not an asserted
computable surjection onto an arbitrary co-c.e. compact set. It uses no
probability law, eventual small-data hypothesis, or infinite-time action.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.QUANTUM_EXCLUSION.BoundedTuringComplexity

universe u v

abbrev BinaryName := Nat → Bool

/-- Abstract coding interface. The computational meanings of core and low
    must be supplied by a native provider. -/
structure Coding (D : Type u) where
  core : Set D
  low : BinaryName → Prop
  sector : Nat → Set D
  realizes : Nat → BinaryName → D → Prop
  realizes_mem : ∀ m p a, realizes m p a → a ∈ sector m
  cover : ∀ m a, a ∈ sector m → ∃ p, realizes m p a
  core_of_low : ∀ m p a, realizes m p a → low p → a ∈ core

/-- Names of failures at one horizon in one compact coding sector. -/
def badNames {D : Type u} (A : ActionProfile D) (M : Coding D)
    (n m : Nat) : Set BinaryName :=
  {p | ∃ a : D, M.realizes m p a ∧ A n a = ∞}

/-- The two nontrivial provider inputs. Reach may use positive-time analytic
    smoothing; lowBasis is the effective closed-class extraction interface. -/
structure HorizonProviders {D : Type u} (A : ActionProfile D) (M : Coding D) where
  reach : ∀ n a, A n a = ∞ →
    ∃ m b, b ∈ M.sector m ∧ A n b = ∞
  lowBasis : ∀ n m, (∃ p : BinaryName, p ∈ badNames A M n m) →
    ∃ p : BinaryName, p ∈ badNames A M n m ∧ M.low p

/-- A nonempty failure event has a witness in the prescribed bounded core. -/
theorem horizon_failure_iff_core {D : Type u} (A : ActionProfile D)
    (M : Coding D) (P : HorizonProviders A M) (n : Nat) :
    (∃ a : D, A n a = ∞) ↔
      (∃ a : D, a ∈ M.core ∧ A n a = ∞) := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h
    obtain ⟨m, b, hb, hbad⟩ := P.reach n a ha
    obtain ⟨p, hp⟩ := M.cover m b hb
    have hex : ∃ q : BinaryName, q ∈ badNames A M n m :=
      ⟨p, ⟨b, hp, hbad⟩⟩
    obtain ⟨q, hq, hlow⟩ := P.lowBasis n m hex
    change ∃ c : D, M.realizes m q c ∧ A n c = ∞ at hq
    obtain ⟨c, hc, hfail⟩ := hq
    exact ⟨c, M.core_of_low m q c hc hlow, hfail⟩
  · intro h
    obtain ⟨a, _, ha⟩ := h
    exact ⟨a, ha⟩

/-- Pointwise QUANTUM_EXCLUSION is equivalent to its restriction to the core.
    This is not a statement of Gaussian measure-one regularity. -/
theorem full_iff_core {D : Type u} (A : ActionProfile D) (M : Coding D)
    (P : HorizonProviders A M) :
    (∀ a : D, a ∈ regularityDomain A) ↔
      (∀ a : D, a ∈ M.core → a ∈ regularityDomain A) := by
  constructor
  · intro h a _
    exact h a
  · intro h a
    change ∀ n, A n a ≠ ∞
    intro n ha
    obtain ⟨b, hb, hbad⟩ :=
      (horizon_failure_iff_core A M P n).mp ⟨a, ha⟩
    exact (h b hb) n hbad

/-- FRONTKNOB is the totality of a search over finite certificate budgets,
    separately at each horizon and each coding sector. -/
def FrontknobTotal (C : Nat → Nat → Nat → Bool) : Prop :=
  ∀ n m, ∃ B, C n m B = true

/-- Soundness and completeness of the finite certificate search. A concrete
    recursive realization of C is an additional computational obligation;
    an arbitrary Lean Bool-valued function does not assert recursiveness. -/
def CertificateContract {D : Type u} (A : ActionProfile D) (M : Coding D)
    (C : Nat → Nat → Nat → Bool) : Prop :=
  ∀ n m, (∃ B, C n m B = true) ↔
    (∀ a : D, a ∈ M.sector m → A n a ≠ ∞)

/-- The totality bridge uses sector reach and the certificate contract. -/
theorem full_iff_frontknob_total {D : Type u} (A : ActionProfile D)
    (M : Coding D) (P : HorizonProviders A M)
    (C : Nat → Nat → Nat → Bool) (hC : CertificateContract A M C) :
    (∀ a : D, a ∈ regularityDomain A) ↔ FrontknobTotal C := by
  constructor
  · intro h n m
    apply (hC n m).mpr
    intro a _
    exact (h a) n
  · intro h a
    change ∀ n, A n a ≠ ∞
    intro n ha
    obtain ⟨m, b, hb, hbad⟩ := P.reach n a ha
    exact (hC n m).mp (h n m) b hb hbad

/-- Exact all-cell receiving theorem. A native dimension/domain index and its
    computational and analytical providers must be instantiated separately. -/
theorem NSE_BOUNDED_TURING_COMPLEXITY_DIMENSIONAL {I : Type v}
    {D : I → Type u} (A : (i : I) → ActionProfile (D i))
    (M : (i : I) → Coding (D i))
    (P : ∀ i, HorizonProviders (A i) (M i))
    (R : (i : I) → D i → Prop)
    (hPDE : ∀ i a, (∀ n, A i n a ≠ ∞) ↔ R i a) :
    (∀ i a, R i a) ↔
      (∀ i a, a ∈ (M i).core → R i a) := by
  constructor
  · intro h i a _
    exact h i a
  · intro h i a
    have hc : ∀ b : D i, b ∈ (M i).core →
        b ∈ regularityDomain (A i) := by
      intro b hb
      exact (hPDE i b).mpr (h i b hb)
    have hfull := (full_iff_core (A i) (M i) (P i)).mpr hc
    exact (hPDE i a).mp (hfull a)

end BTierLeanTreeMirror.QUANTUM_EXCLUSION.BoundedTuringComplexity
