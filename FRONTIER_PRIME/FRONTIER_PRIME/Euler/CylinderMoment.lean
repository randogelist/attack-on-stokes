import FRONTIER_PRIME.Euler.CylinderIntegral
import FRONTIER_PRIME.Euler.Unfolding

namespace FrontierPrime.Expanded
open MeasureTheory TheEndOfRH NumberField
attribute [local instance] kFieldNumberField
set_option autoImplicit false
noncomputable section

variable {Y : Type} [MeasurableSpace Y]
variable {Ω d : Type} [MeasurableSpace Ω] [Fintype d] [Nonempty d]

theorem E09_of_cylinder {m n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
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
    (v : PositiveIdeal (KField m n) → LogSpace (rCount m n) (cCount m n))
    (hv : ∀ I, weightedLog (v I) = Real.log (Ideal.absNorm I.val : ℝ) - logDiscK m n / 2)
    (ν : Measure Y) [SFinite ν] (P : ℝ × Y → LogSpace (rCount m n) (cCount m n))
    (hp' : MeasurePreserving P (volume.prod ν) (volume.restrict S))
    (ht : ∀ p : ℝ × Y, weightedLog (P p) = p.1)
    (he : ∀ t, latticeTrace μ (fun s w => scaleFrame (A w) s) t =
      ∫ y, orbitTrace U v (P (t,y)) ∂ν)
    (F : DedekindContinuation (KField m n)) : E09_HadamardProduct F := by
  refine E09_of_unfolding μ D hD A hm B hb hp ?_ F
  intro x hx
  simp_rw [he]
  exact cylinder_moment F hS hg _ v hv ν P hp' ht hx

end
end FrontierPrime.Expanded
