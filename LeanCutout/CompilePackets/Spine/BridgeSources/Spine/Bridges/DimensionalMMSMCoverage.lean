import Spine.Bridges.DimensionalMMSMCanonicalFrontier
import StrongMeasuremanFiniteSections

/-!
# Unified fixed-law coverage package for dimensional MMSM

Every dimension/domain-specific argument now enters through the same five
fields: a measurable cutoff budget, finite-budget soundness for the physical
section union, pathwise escape at infinite budget, and fixed-law tightness
along one deterministic cofinal subsequence.

The periodic three-dimensional QFB budget, periodic capped budgets in higher
dimensions, and Euclidean cutoff budgets with infrared calibration are only
different providers of this common interface.  Once a provider exists, the
finite-section theorem gives section mass one and the existing canonical
frontier theorem supplies the selected GGH architecture and both null
exception classes.

This is source preparation only.  No provider, native work pass, axiom audit
or final certification is asserted here.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalMMSMCoverage

open MeasureTheory Set Filter
open scoped ENNReal Topology
open D3_QFB.EnergyPath
open AttackOnStokes.Bridges.DimensionalGGHMMSM
open AttackOnStokes.Bridges.DimensionalMMSMCanonicalFrontier

noncomputable section

/-- Common probability interface for all dimensional/domain coverage routes.

`budget n a` may be a spherical periodic QFB action, a capped periodic action,
or a Euclidean cutoff action with its low-frequency coordinate.  The root
uses only the five displayed properties, not the internal formula. -/
structure CoveragePackage {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (target : Set S) where
  budget : ℕ → S → ℝ≥0∞
  measurable : ∀ n, Measurable (budget n)
  finite_to_target : {a | (⨆ n, budget n a) < ⊤} ⊆ target
  escape : ∀ a, (⨆ n, budget n a) = ⊤ →
    Tendsto (fun n => budget n a) atTop (𝓝 ⊤)
  tight : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    StrongMeasureman.tightAlong μ budget φ

/-- A unified coverage package gives full mass to its target.  The only
probability input is tightness; pathwise escape converts it to null mass of
the infinite-budget event, and finite-budget soundness transports mass one
to the target. -/
theorem target_mass_one {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] {target : Set S}
    (P : CoveragePackage μ target) :
    μ target = 1 := by
  let K : S → ℝ≥0∞ := fun a => ⨆ n, P.budget n a
  have hnull : μ {a | K a = ⊤} = 0 := by
    have H :=
      (StrongMeasureman.infiniteBudget_null_iff_exists_tight_subsequence
        μ P.budget P.measurable P.escape).2 P.tight
    simpa only [K] using H
  have hK : Measurable K := Measurable.iSup P.measurable
  let finiteBudget : Set S := {a | K a < ⊤}
  have hfinite : MeasurableSet finiteBudget :=
    measurableSet_lt hK measurable_const
  have hcomp : finiteBudgetᶜ = {a | K a = ⊤} := by
    ext a
    simp [finiteBudget]
  have hfull : μ finiteBudget = 1 := by
    apply (prob_compl_eq_zero_iff hfinite).1
    rw [hcomp]
    exact hnull
  apply le_antisymm prob_le_one
  calc
    1 = μ finiteBudget := hfull.symm
    _ ≤ μ target := measure_mono fun a ha => by
      apply P.finite_to_target
      simpa only [finiteBudget, K, mem_setOf_eq] using ha

/-- Specialization of the common package to the physical finite-action
section union used by the dimensional GGH receiver. -/
abbrev SectionCoveragePackage
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω) {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (physicalDatum : S → Field M)
    (charge mid : Field M → ℝ≥0∞) (D ν : ℝ) :=
  CoveragePackage μ (sectionUnion M physicalDatum charge mid D ν)

/-- The unified package discharges exactly the section-mass premise of the
canonical dimensional frontier. -/
theorem section_mass_one_of_coverage
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω) {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (physicalDatum : S → Field M)
    (charge mid : Field M → ℝ≥0∞) (D ν : ℝ)
    (P : SectionCoveragePackage M μ physicalDatum charge mid D ν) :
    μ (sectionUnion M physicalDatum charge mid D ν) = 1 :=
  target_mass_one μ P

/-- All-dimensional/all-domain canonical MMSM from one coverage package per
viscosity.  This replaces the former case split by one common provider type;
all domain-specific work is confined to construction of `coverage`. -/
theorem MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS_OF_COVERAGE
    (d : ℕ) (hd : 2 ≤ d)
    (Ω : AttackOnStokes.Bridges.DimensionalGGHMMSM.Domain)
    {S H X F Z : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [LieRing S] [Module ℝ S]
    [TopologicalSpace Z] [AddCommGroup Z] [Module ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : Measure S) [IsProbabilityMeasure μ] (D : ℝ) (hD : 0 < D)
    (physicalDatum : S → Field (model d Ω))
    (C : ℝ → NativeModel (model d Ω)
      (S:=S) (H:=H) (X:=X) (F:=F) (Z:=Z))
    (sameData : ∀ ν : ℝ, 0 < ν →
      datum (model d Ω) (C ν) = physicalDatum)
    (restart : ∀ ν : ℝ, 0 < ν →
      HilbertRestartInputs (model d Ω) (charge d Ω) (midpoint d Ω) D ν)
    (native : ∀ ν : ℝ, 0 < ν →
      NativeInputs (model d Ω) (C ν) (midpoint d Ω) ν)
    (hA : ∀ ν : ℝ, 0 < ν →
      MeasurableSet (admitted (model d Ω) (C ν)))
    (coverage : ∀ ν : ℝ, 0 < ν →
      SectionCoveragePackage (model d Ω) μ physicalDatum
        (charge d Ω) (midpoint d Ω) D ν) :
    ∀ ν : ℝ, 0 < ν →
      ArchitectureAt (model d Ω) (C ν) (charge d Ω) (midpoint d Ω) D ν ∧
      StrongMeasureman.AllDimensions.FrontierAt μ
        (canonicalModel (model d Ω) (C ν) ν) ∧
      μ (canonicalModel (model d Ω) (C ν) ν).regularᶜ = 0 ∧
      μ ((canonicalModel (model d Ω) (C ν) ν).regular \
        StrongMeasureman.AllDimensions.Model.admitted
          (canonicalModel (model d Ω) (C ν) ν)) = 0 := by
  apply MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS_OF_SECTION_MASS
    d hd Ω μ D hD physicalDatum C sameData restart native hA
  intro ν hν
  exact section_mass_one_of_coverage
    (model d Ω) μ physicalDatum (charge d Ω) (midpoint d Ω) D ν
    (coverage ν hν)

#check @CoveragePackage
#check @target_mass_one
#check @section_mass_one_of_coverage
#check @MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS_OF_COVERAGE

end
end AttackOnStokes.Bridges.DimensionalMMSMCoverage
