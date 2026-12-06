import BTierLeanTreeMirror.NativeImports.Nativizer02.ProbabilityMass

/-!
# QUANTUM_EXCLUSION: the finite-horizon regularity domain

The profile is indexed by `Nat`; physical providers interpret index `n` as
the positive horizon `n + 1`. Finiteness is required at every finite horizon.
It is not a uniform bound in the horizon and does not assert finiteness of an
infinite-time action.

These are generic set identities. Identifying this domain with ordinary NSE
regularity requires the explicit finite-horizon continuation criterion from
the physical provider. No Gaussian law enters the definition of the domain.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.QUANTUM_EXCLUSION

universe u

/-- Nonnegative extended-real action at each positive finite horizon. -/
abbrev ActionProfile (D : Type u) := Nat → D → ℝ≥0∞

/-- Data with finite action at one horizon. -/
def finiteRegularity {D : Type u} (A : ActionProfile D) (n : Nat) : Set D :=
  {a | A n a ≠ ∞}

/-- The regularity domain determined by all finite horizons. -/
def regularityDomain {D : Type u} (A : ActionProfile D) : Set D :=
  {a | ∀ n, A n a ≠ ∞}

/-- The exceptional event. It may be empty, nonempty and null, or positive mass. -/
def badSet {D : Type u} (A : ActionProfile D) : Set D :=
  (regularityDomain A)ᶜ

@[simp] theorem mem_finiteRegularity_iff {D : Type u}
    (A : ActionProfile D) (n : Nat) (a : D) :
    a ∈ finiteRegularity A n ↔ A n a ≠ ∞ := Iff.rfl

@[simp] theorem mem_regularityDomain_iff {D : Type u}
    (A : ActionProfile D) (a : D) :
    a ∈ regularityDomain A ↔ ∀ n, A n a ≠ ∞ := Iff.rfl

/-- The all-horizon domain is the countable intersection of finite-action events. -/
theorem regularityDomain_eq_iInter {D : Type u} (A : ActionProfile D) :
    regularityDomain A = ⋂ n, finiteRegularity A n := by
  ext a
  simp [regularityDomain, finiteRegularity]

/-- Failure occurs at some finite horizon; no infinite-time bound is inserted. -/
theorem badSet_eq_iUnion {D : Type u} (A : ActionProfile D) :
    badSet A = ⋃ n, {a | A n a = ∞} := by
  classical
  ext a
  simp [badSet, regularityDomain]

theorem regularityDomain_subset_finiteRegularity {D : Type u}
    (A : ActionProfile D) (n : Nat) :
    regularityDomain A ⊆ finiteRegularity A n :=
  fun _ ha => ha n

theorem infiniteAction_subset_badSet {D : Type u}
    (A : ActionProfile D) (n : Nat) :
    {a | A n a = ∞} ⊆ badSet A := by
  intro a ha hregular
  exact hregular n ha

/-- Increasing action makes the finite-horizon regularity events decreasing. -/
theorem finiteRegularity_antitone {D : Type u} (A : ActionProfile D)
    (hmono : Monotone A) : Antitone (finiteRegularity A) := by
  intro m n hmn a ha hm
  apply ha
  apply top_unique
  rw [← hm]
  exact hmono hmn a

/-- Provider boundary identifying the abstract domain with physical regularity. -/
theorem regularityDomain_eq_of_criterion {D : Type u} (A : ActionProfile D)
    (R : Set D)
    (hcriterion : ∀ a, (∀ n, A n a ≠ ∞) ↔ a ∈ R) :
    regularityDomain A = R := by
  ext a
  exact hcriterion a

theorem measurable_regularityDomain {D : Type u} [MeasurableSpace D]
    (A : ActionProfile D)
    (hfinite : ∀ n, MeasurableSet (finiteRegularity A n)) :
    MeasurableSet (regularityDomain A) := by
  rw [regularityDomain_eq_iInter]
  exact MeasurableSet.iInter hfinite

theorem measurable_badSet {D : Type u} [MeasurableSpace D]
    (A : ActionProfile D)
    (hfinite : ∀ n, MeasurableSet (finiteRegularity A n)) :
    MeasurableSet (badSet A) :=
  (measurable_regularityDomain A hfinite).compl

end BTierLeanTreeMirror.QUANTUM_EXCLUSION
