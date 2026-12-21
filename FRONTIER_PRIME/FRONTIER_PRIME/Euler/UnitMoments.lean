import FRONTIER_PRIME.Euler.UnitBasis
import FRONTIER_PRIME.Euler.LogCylinder
import FRONTIER_PRIME.Euler.CylinderIntegral
import FRONTIER_PRIME.Euler.GeneratorVector
import FRONTIER_PRIME.Euler.LatticeMoments

/-! The inverse classes, generators and transverse measure are now fixed.
The Haar constant is prescribed by the log chart. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField MeasureTheory TheEndOfRH
open NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped Classical
set_option autoImplicit false
noncomputable section

attribute [local instance] logAction logAction_measurable logAction_invariant

variable (K : Type) [Field K] [NumberField K]

def unitBox := ZSpan.fundamentalDomain (Module.Basis.ofZLatticeBasis ℝ (unitLattice K) (basisUnitLattice K))

theorem cylinder_domain :
    IsAddFundamentalDomain (Powers K) (logCylinder (archChart K) (unitBox K)) volume := by
  let b := Module.Basis.ofZLatticeBasis ℝ (unitLattice K) (basisUnitLattice K)
  let L := Submodule.span ℤ (Set.range b)
  have he : L = unitLattice K := Module.Basis.ofZLatticeBasis_span ℝ (unitLattice K) (basisUnitLattice K)
  let e : ↥(unitLattice K) ≃ ↥L := Equiv.subtypeEquivRight
    (fun x => show x ∈ unitLattice K ↔ x ∈ L by rw [he])
  refine logCylinder_fundamental (archChart K) b ((exponentEquiv K).trans e) ?_
  exact chart_translate K

def generatorTrace (δ : ℝ) (ν : Measure (logSpace K)) (t : ℝ) : ℝ :=
  ∫ y, orbitTrace (Powers K) (fun I : PositiveIdeal K => generatorVector I δ)
    (archChart K (t,y)) ∂ν

theorem generatorTrace_spec :
    ∃ ν : Measure (logSpace K), IsFiniteMeasure ν ∧
      MeasurePreserving (archChart K) (volume.prod ν)
        (volume.restrict (logCylinder (archChart K) (unitBox K))) ∧
      (∃ c : NNReal, ν = c • (volume.restrict (unitBox K))) ∧
      ∀ (_F : DedekindContinuation K) (δ x : ℝ), 2 ≤ x →
      (∫ t, generatorTrace K δ ν t * Real.exp (x * t)) =
        ∑' I : Ideal (𝓞 K), logCell (InfinitePlace.nrRealPlaces K)
          (InfinitePlace.nrComplexPlaces K) δ (Ideal.absNorm I) x := by
  obtain ⟨ν,hν,hp,hs⟩ := cylinder_measure (archChart K) (unitBox K)
    (ZSpan.fundamentalDomain_measurableSet _) (ZSpan.fundamentalDomain_isBounded _)
  letI : IsFiniteMeasure ν := hν
  refine ⟨ν,hν,hp,hs,?_⟩
  intro F δ x hx
  exact cylinder_moment F (cylinder_domain K) (logAction_weight K)
    δ (fun I => generatorVector I δ) (fun I => generatorVector_weight I δ)
    ν (archChart K) hp (archChart_weight K) hx

end
end FrontierPrime.Expanded.IdealOrbit
