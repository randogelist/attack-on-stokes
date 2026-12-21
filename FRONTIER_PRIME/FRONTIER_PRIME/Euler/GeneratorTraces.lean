import FRONTIER_PRIME.Euler.GeneratorVector
import FRONTIER_PRIME.Euler.CylinderMoment

/-! The inverse ideal class supplies the normalized generator for every I. -/
namespace FrontierPrime.Expanded
open MeasureTheory TheEndOfRH NumberField
attribute [local instance] kFieldNumberField
set_option autoImplicit false

variable {Ω Y d : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [Fintype d] [Nonempty d]

theorem E09_of_generator_traces {m n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (D : Ω → Ω) (hD : MeasurePreserving D μ μ) (A : Ω → LatticeFrame d)
    (hm : ∀ x : d → ℝ, Measurable (fun w => ‖A w x‖))
    (B : LatticeFrame d) (hb : ∀ w x, ‖B x‖ ≤ ‖A w x‖)
    (hp : ∀ᵐ w ∂μ, LatticePair (A w) (A (D w)) 1)
    {S : Set (LogSpace (rCount m n) (cCount m n))}
    {U : Type} [AddGroup U] [Countable U]
    [AddAction U (LogSpace (rCount m n) (cCount m n))]
    [MeasurableConstVAdd U (LogSpace (rCount m n) (cCount m n))]
    [VAddInvariantMeasure U (LogSpace (rCount m n) (cCount m n)) volume]
    (hS : IsAddFundamentalDomain U S volume)
    (hg : ∀ (g : U) (u : LogSpace (rCount m n) (cCount m n)), weightedLog (g +ᵥ u) = weightedLog u)
    (ν : Measure Y) [SFinite ν] (P : ℝ × Y → LogSpace (rCount m n) (cCount m n))
    (hp' : MeasurePreserving P (volume.prod ν) (volume.restrict S))
    (ht : ∀ p : ℝ × Y, weightedLog (P p) = p.1)
    (he : ∀ t, latticeTrace μ (fun s w => scaleFrame (A w) s) t =
      ∫ y, orbitTrace U (fun I : PositiveIdeal (KField m n) => generatorVector I (logDiscK m n)) (P (t,y)) ∂ν)
    (F : DedekindContinuation (KField m n)) : E09_HadamardProduct F := by
  exact E09_of_cylinder μ D hD A hm B hb hp hS hg
    (fun I => generatorVector I (logDiscK m n))
    (fun I => generatorVector_weight I (logDiscK m n)) ν P hp' ht he F

end FrontierPrime.Expanded