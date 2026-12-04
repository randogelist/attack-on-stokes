import Spine.Bridges.DimensionalGGHMMSM
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.dependencies.MMObjects

/-!
# All-dimensional physical MMSM to the canonical frontier

The dimensional GGH receiver already contains the physical admission set,
ordinary regularity set and both null-exception conclusions.  This file
performs two reductions.

First, it factors the physical frontier at the exact probability boundary:
full mass of the finite-action section union.  Universal all-data Hilbert
admission is not required by this factorization.  Second, it packages the
selected GGH representatives as the witness type of the canonical
`StrongMeasureman.AllDimensions.Model` and transports the physical frontier
and null exceptions to that model.

The theorem remains conditional on fixed-law section coverage, native model
calibration, restart estimates and admission measurability.  This is source
preparation only; no native work pass or final certification is asserted.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalMMSMCanonicalFrontier

open MeasureTheory Set
open scoped ENNReal
open D3_QFB.EnergyPath
open AttackOnStokes.Bridges.DimensionalGGHMMSM

noncomputable section

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω)
variable {S H X F Z : Type*}
    [TopologicalSpace S] [LieRing S] [Module ℝ S]
    [TopologicalSpace Z] [AddCommGroup Z] [Module ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

variable (C : NativeModel M (S:=S) (H:=H) (X:=X) (F:=F) (Z:=Z))

/-- A canonical witness retains both the original smooth datum and an actual
selected strict GGH representative with that calibrated readout. -/
abbrev SelectedWitness :=
  Σ a : S, {w : Rep M C // w.readout = C.incl a}

/-- Canonical Strong-Measureman model associated with one calibrated native
GGH model and one viscosity. -/
def canonicalModel (ν : ℝ) : StrongMeasureman.AllDimensions.Model S where
  Witness := SelectedWitness M C
  trace := fun w => w.1
  regular := regular M C ν

/-- The canonical trace range is exactly the physical strict-admission set. -/
theorem canonical_admitted (ν : ℝ) :
    StrongMeasureman.AllDimensions.Model.admitted (canonicalModel M C ν) =
      admitted M C := by
  ext a
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.2.1, w.2.2⟩
  · rintro ⟨w, hw⟩
    exact ⟨⟨a, ⟨w, hw⟩⟩, rfl⟩

/-- Exact probability reduction for the physical dimensional receiver.
Once the finite-action section union has mass one, calibrated restart and
native realization place that union inside strict GGH admission. -/
theorem physical_frontier_of_section_mass [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    {charge mid : Field M → ℝ≥0∞} {D ν : ℝ}
    (restart : HilbertRestartInputs M charge mid D ν)
    (N : NativeInputs M C mid ν)
    (hA : MeasurableSet (admitted M C))
    (hMass : μ (sectionUnion M (datum M C) charge mid D ν) = 1) :
    ArchitectureAt M C charge mid D ν ∧ FrontierAt M C μ ν := by
  have hsub : sectionUnion M (datum M C) charge mid D ν ⊆ admitted M C := by
    intro a ha
    obtain ⟨n, hn⟩ := mem_iUnion.mp ha
    obtain ⟨k, hk⟩ := mem_iUnion.mp hn
    exact section_admitted M C restart N n k hk
  have hfull : μ (admitted M C) = 1 := by
    apply le_antisymm prob_le_one
    calc
      1 = μ (sectionUnion M (datum M C) charge mid D ν) := hMass.symm
      _ ≤ μ (admitted M C) := measure_mono hsub
  have sound := admitted_sound M C N
  have hnull : μ (admitted M C)ᶜ = 0 :=
    (prob_compl_eq_zero_iff hA).2 hfull
  refine ⟨GGH_ARCHITECTURE_OF_NATIVE_INPUTS M C restart N,
    hA, sound, hfull, ?_, ?_⟩
  · exact measure_mono_null (fun a ha hmem => ha (sound hmem)) hnull
  · exact measure_mono_null (fun _ ha => ha.2) hnull

/-- Forget only the extra null-exception fields and retain the canonical
frontier statement with the actual selected-representative witness type. -/
theorem canonical_frontier_of_physical [MeasurableSpace S]
    (μ : Measure S) (ν : ℝ) (h : FrontierAt M C μ ν) :
    StrongMeasureman.AllDimensions.FrontierAt μ (canonicalModel M C ν) := by
  rcases h with ⟨hA, hs, hfull, _, _⟩
  unfold StrongMeasureman.AllDimensions.FrontierAt
  rw [canonical_admitted M C ν]
  exact ⟨hA, hs, hfull⟩

/-- The two physical exception classes are definitionally the canonical
irregular and regular-but-unadmitted exception classes. -/
theorem canonical_exceptions_of_physical [MeasurableSpace S]
    (μ : Measure S) (ν : ℝ) (h : FrontierAt M C μ ν) :
    μ (canonicalModel M C ν).regularᶜ = 0 ∧
      μ ((canonicalModel M C ν).regular \
        StrongMeasureman.AllDimensions.Model.admitted
          (canonicalModel M C ν)) = 0 := by
  rcases h with ⟨_, _, _, hirregular, hgap⟩
  constructor
  · exact hirregular
  · rw [canonical_admitted M C ν]
    exact hgap

/-- Canonical E0/E5/E6 handoff from the single remaining fixed-law section
coverage statement. -/
theorem canonical_frontier_of_section_mass [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    {charge mid : Field M → ℝ≥0∞} {D ν : ℝ}
    (restart : HilbertRestartInputs M charge mid D ν)
    (N : NativeInputs M C mid ν)
    (hA : MeasurableSet (admitted M C))
    (hMass : μ (sectionUnion M (datum M C) charge mid D ν) = 1) :
    ArchitectureAt M C charge mid D ν ∧
      StrongMeasureman.AllDimensions.FrontierAt μ (canonicalModel M C ν) ∧
      μ (canonicalModel M C ν).regularᶜ = 0 ∧
      μ ((canonicalModel M C ν).regular \
        StrongMeasureman.AllDimensions.Model.admitted
          (canonicalModel M C ν)) = 0 := by
  obtain ⟨architecture, physical⟩ :=
    physical_frontier_of_section_mass M C μ restart N hA hMass
  have canonical := canonical_frontier_of_physical M C μ ν physical
  have exceptions := canonical_exceptions_of_physical M C μ ν physical
  exact ⟨architecture, canonical, exceptions.1, exceptions.2⟩

/-- All-dimensional/all-domain receiver at the reduced probability boundary.
The smooth datum map and probability law are fixed independently of viscosity;
the route-specific work is compressed to mass one of the corresponding
finite-action section union. -/
theorem MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS_OF_SECTION_MASS
    (d : ℕ) (_hd : 2 ≤ d)
    (Ω : AttackOnStokes.Bridges.DimensionalGGHMMSM.Domain)
    {S H X F Z : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [LieRing S] [Module ℝ S]
    [TopologicalSpace Z] [AddCommGroup Z] [Module ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : Measure S) [IsProbabilityMeasure μ] (D : ℝ) (_hD : 0 < D)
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
    (sectionMass : ∀ ν : ℝ, 0 < ν →
      μ (sectionUnion (model d Ω) physicalDatum
        (charge d Ω) (midpoint d Ω) D ν) = 1) :
    ∀ ν : ℝ, 0 < ν →
      ArchitectureAt (model d Ω) (C ν) (charge d Ω) (midpoint d Ω) D ν ∧
      StrongMeasureman.AllDimensions.FrontierAt μ
        (canonicalModel (model d Ω) (C ν) ν) ∧
      μ (canonicalModel (model d Ω) (C ν) ν).regularᶜ = 0 ∧
      μ ((canonicalModel (model d Ω) (C ν) ν).regular \
        StrongMeasureman.AllDimensions.Model.admitted
          (canonicalModel (model d Ω) (C ν) ν)) = 0 := by
  intro ν hν
  have hMass := sectionMass ν hν
  rw [← sameData ν hν] at hMass
  exact canonical_frontier_of_section_mass
    (model d Ω) (C ν) μ (restart ν hν) (native ν hν) (hA ν hν) hMass

#check @canonical_admitted
#check @physical_frontier_of_section_mass
#check @canonical_frontier_of_section_mass
#check @MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS_OF_SECTION_MASS

end
end AttackOnStokes.Bridges.DimensionalMMSMCanonicalFrontier
