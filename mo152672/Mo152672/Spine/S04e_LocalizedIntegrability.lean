import Mo152672.Spine.S05_GlobalMemLp

/-!
# S04e — finite-measure integrability for localized products

This converts the compiled L-infinity multiplier estimate into the
integrability hypotheses required by S04c. The finite-measure condition
is explicit; for applications it is supplied by restricting Euclidean
volume to a compact set.
-/

namespace OMA.S_mo_152672.Spine

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable [IsFiniteMeasure μ]
variable {p : ℝ≥0∞} {a f : X → ℝ}

/-- A finite-Lp derivative multiplied by an L-infinity coefficient is
integrable on a finite-measure localization region. -/
theorem localizedTerm_integrable
    (hp : 1 ≤ p)
    (hf : MemLp f p μ) (ha : MemLp a ∞ μ) :
    Integrable (fun x => a x * f x) μ := by
  exact (localizedTerm_memLp hf ha).integrable hp

/-- Finite sums of localized products remain integrable. -/
theorem localizedFiniteSum_integrable
    {ι : Type*} [Fintype ι]
    {a f : ι → X → ℝ}
    (hp : 1 ≤ p)
    (hcoeff : ∀ i : ι, MemLp (a i) ∞ μ)
    (hderiv : ∀ i : ι, MemLp (f i) p μ) :
    Integrable (fun x => ∑ i : ι, a i x * f i x) μ := by
  classical
  have hterm (i : ι) : Integrable (fun x => a i x * f i x) μ :=
    localizedTerm_integrable hp (hderiv i) (hcoeff i)
  simpa only [Finset.sum_apply] using
    (integrable_finset_sum (s := Finset.univ) (f := fun i x => a i x * f i x)
      (fun i hi => hterm i))

end OMA.S_mo_152672.Spine
