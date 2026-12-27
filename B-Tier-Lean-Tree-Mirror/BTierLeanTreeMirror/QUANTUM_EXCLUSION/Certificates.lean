import BTierLeanTreeMirror.QUANTUM_EXCLUSION.Measure
import BTierLeanTreeMirror.NativeImports.Nativizer05.MeasureWindow
import BTierLeanTreeMirror.NativeImports.Nativizer04.WindowContinuity

/-!
# QUANTUM_EXCLUSION finite certificate exhaustion

A countable certificate catalogue supplies finite prefixes for each positive
horizon (index `n` denotes the physical horizon `n + 1`). Soundness and
completeness identify its horizon event with finite action. The decreasing
horizon and increasing budget limits are kept in that order.

Theorems here consume the catalogue and its hypotheses. They do not construct
native NSE certificates or a Gaussian estimate proving that prefix masses
exhaust one. Countable exhaustion alone supplies no effective convergence rate.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.QUANTUM_EXCLUSION

universe u

/-- A countable family of certificate regions for every finite horizon. -/
structure CertificateFamily (D : Type u) where
  region : Nat → Nat → Set D

namespace CertificateFamily

variable {D : Type u} (C : CertificateFamily D)

/-- The first `N + 1` regions at horizon index `n`. -/
def «prefix» (n N : Nat) : Set D :=
  {a | ∃ j, j ≤ N ∧ a ∈ C.region n j}

/-- The event admitting some certificate at this finite horizon. -/
def horizon (n : Nat) : Set D := ⋃ j, C.region n j

/-- The event admitting a certificate at every finite horizon. -/
def domain : Set D := ⋂ n, C.horizon n

/-- Physical soundness and completeness are explicit inputs, independently of
any chosen probability measure or selected global GGH representation. -/
def SoundComplete (A : ActionProfile D) : Prop :=
  ∀ n, C.horizon n = finiteRegularity A n

theorem prefix_monotone (n : Nat) : Monotone (C.prefix n) := by
  intro N K hNK a ha
  obtain ⟨j, hj, hja⟩ := ha
  exact ⟨j, hj.trans hNK, hja⟩

theorem prefix_subset_horizon (n N : Nat) : C.prefix n N ⊆ C.horizon n := by
  intro a ha
  obtain ⟨j, _hj, hja⟩ := ha
  exact Set.mem_iUnion.mpr ⟨j, hja⟩

theorem domain_subset_horizon (n : Nat) : C.domain ⊆ C.horizon n := by
  intro a ha
  exact Set.mem_iInter.mp ha n

/-- Finite catalogue prefixes exhaust the horizon event pointwise. -/
theorem prefix_exhaust (n : Nat) :
    (⋃ N, C.prefix n N) = C.horizon n := by
  ext a
  constructor
  · intro ha
    obtain ⟨N, hN⟩ := Set.mem_iUnion.mp ha
    exact C.prefix_subset_horizon n N hN
  · intro ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨j, j, le_rfl, hj⟩

/-- A sound and complete physical catalogue defines exactly the finite-action
regularity domain. This is separate from realization by a selected GGH model. -/
theorem domain_eq_regularityDomain (A : ActionProfile D)
    (hcomplete : C.SoundComplete A) : C.domain = regularityDomain A := by
  ext a
  constructor
  · intro ha n
    have hn : a ∈ C.horizon n := Set.mem_iInter.mp ha n
    rw [hcomplete n] at hn
    exact hn
  · intro ha
    apply Set.mem_iInter.mpr
    intro n
    rw [hcomplete n]
    exact ha n

theorem prefix_subset_finiteRegularity (A : ActionProfile D)
    (hcomplete : C.SoundComplete A) (n N : Nat) :
    C.prefix n N ⊆ finiteRegularity A n := by
  rw [← hcomplete n]
  exact C.prefix_subset_horizon n N

/-- Monotonicity of the physical action supplies horizon shortening once the
catalogue is sound and complete. -/
theorem horizon_antitone_of_action (A : ActionProfile D)
    (hcomplete : C.SoundComplete A) (hmono : Monotone A) :
    Antitone C.horizon := by
  intro m n hmn a ha
  rw [hcomplete m]
  apply finiteRegularity_antitone A hmono hmn
  rw [← hcomplete n]
  exact ha

section Measure

variable [MeasurableSpace D]

theorem measurable_prefix
    (hregion : ∀ n j, MeasurableSet (C.region n j)) (n N : Nat) :
    MeasurableSet (C.prefix n N) := by
  have hset : C.prefix n N = ⋃ j, ⋃ (_ : j ≤ N), C.region n j := by
    ext a
    simp only [«prefix», Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
  rw [hset]
  exact NativeImports.Nativizer04.MeasurableSetCore.iUnion_nat fun j =>
    NativeImports.Nativizer04.MeasurableSetCore.iUnion_countable fun _ => hregion n j

theorem measurable_horizon
    (hregion : ∀ n j, MeasurableSet (C.region n j)) (n : Nat) :
    MeasurableSet (C.horizon n) :=
  NativeImports.Nativizer04.MeasurableSetCore.iUnion_nat (hregion n)

theorem measurable_domain
    (hregion : ∀ n j, MeasurableSet (C.region n j)) :
    MeasurableSet C.domain :=
  NativeImports.Nativizer04.MeasurableSetCore.iInter_nat (C.measurable_horizon hregion)

theorem measurable_finiteRegularity (A : ActionProfile D)
    (hcomplete : C.SoundComplete A)
    (hregion : ∀ n j, MeasurableSet (C.region n j)) (n : Nat) :
    MeasurableSet (finiteRegularity A n) := by
  rw [← hcomplete n]
  exact C.measurable_horizon hregion n

/-- Inner limit: increasing finite prefixes recover one horizon's mass. -/
theorem horizon_mass (μ : Measure D) (n : Nat) :
    μ (C.horizon n) = ⨆ N, μ (C.prefix n N) := by
  rw [← C.prefix_exhaust n]
  exact NativeImports.Nativizer05.MeasureWindow.measure_iUnion_monotone_nat
    (C.prefix_monotone n)

/-- Measurable-prefix variant: use only the specialized continuity proof.
The original unrestricted horizon_mass remains available. -/
theorem horizon_mass_measurable (μ : Measure D)
    (hregion : ∀ n j, MeasurableSet (C.region n j)) (n : Nat) :
    μ (C.horizon n) = ⨆ N, μ (C.prefix n N) := by
  rw [← C.prefix_exhaust n]
  exact NativeImports.Nativizer04.WindowContinuity.measure_iUnion_nat
    (C.prefix_monotone n) (C.measurable_prefix hregion n)

/-- Exact ordered exhaustion identity. The outer infimum runs over increasing
time horizons; the inner supremum runs over increasing catalogue budgets. -/
theorem domain_mass (μ : Measure D) [IsProbabilityMeasure μ]
    (hregion : ∀ n j, MeasurableSet (C.region n j))
    (hshorten : Antitone C.horizon) :
    μ C.domain = ⨅ n, ⨆ N, μ (C.prefix n N) := by
  change μ (⋂ n, C.horizon n) = ⨅ n, ⨆ N, μ (C.prefix n N)
  rw [NativeImports.Nativizer04.WindowContinuity.measure_iInter_nat
    (μ := μ) hshorten (C.measurable_horizon hregion)]
  simp_rw [C.horizon_mass_measurable μ hregion]

/-- Full mass is exactly prefix mass exhaustion at every finite horizon. -/
theorem full_mass_iff_prefix_full (μ : Measure D) [IsProbabilityMeasure μ]
    (hregion : ∀ n j, MeasurableSet (C.region n j))
    (hshorten : Antitone C.horizon) :
    μ C.domain = 1 ↔ ∀ n, (⨆ N, μ (C.prefix n N)) = 1 := by
  constructor
  · intro hfull n
    rw [← C.horizon_mass μ n]
    apply le_antisymm NativeImports.Nativizer02.ProbabilityMass.prob_le_one
    calc
      1 = μ C.domain := hfull.symm
      _ ≤ μ (C.horizon n) := measure_mono (C.domain_subset_horizon n)
  · intro hfull
    rw [C.domain_mass μ hregion hshorten]
    simp [hfull]

/-- The same exhaustion identity after the physical catalogue identification. -/
theorem regularityDomain_mass (μ : Measure D) [IsProbabilityMeasure μ]
    (A : ActionProfile D) (hcomplete : C.SoundComplete A)
    (hregion : ∀ n j, MeasurableSet (C.region n j))
    (hshorten : Antitone C.horizon) :
    μ (regularityDomain A) = ⨅ n, ⨆ N, μ (C.prefix n N) := by
  rw [← C.domain_eq_regularityDomain A hcomplete]
  exact C.domain_mass μ hregion hshorten

/-- Exact exceptional mass from ordered certificate exhaustion. A value of
zero still requires that every finite-horizon prefix supremum equal one. -/
theorem defect_eq_one_sub_prefix_mass (μ : Measure D) [IsProbabilityMeasure μ]
    (A : ActionProfile D) (hcomplete : C.SoundComplete A)
    (hregion : ∀ n j, MeasurableSet (C.region n j))
    (hshorten : Antitone C.horizon) :
    defect μ A = 1 - (⨅ n, ⨆ N, μ (C.prefix n N)) := by
  rw [defect_eq_one_sub_mass μ A
    (C.measurable_finiteRegularity A hcomplete hregion)]
  rw [C.regularityDomain_mass μ A hcomplete hregion hshorten]

/-- Certificate mass exhaustion is an exact formulation of the still-required
zero-defect estimate, rather than a proof that this estimate holds. -/
theorem zeroDefect_iff_prefix_full (μ : Measure D) [IsProbabilityMeasure μ]
    (A : ActionProfile D) (hcomplete : C.SoundComplete A)
    (hregion : ∀ n j, MeasurableSet (C.region n j))
    (hshorten : Antitone C.horizon) :
    ZeroDefect μ A ↔ ∀ n, (⨆ N, μ (C.prefix n N)) = 1 := by
  rw [zeroDefect_iff_full_regularityDomain μ A
    (C.measurable_finiteRegularity A hcomplete hregion)]
  rw [← C.domain_eq_regularityDomain A hcomplete]
  exact C.full_mass_iff_prefix_full μ hregion hshorten

end Measure

end CertificateFamily

end BTierLeanTreeMirror.QUANTUM_EXCLUSION
