import Mo152672.Spine.S04e_LocalizedIntegrability
import Mo152672.Spine.S04d_CutoffTestSupport

/-!
# S04h — derive first-order product integrability from InWkpLoc

The compact localization set K is the closed support of the cutoff.
The weak derivative datum and the function itself are locally Lp on K.
The smooth compactly supported coefficients are L-infinity. S04e then
gives integrability on the restricted measure, and support localization
lifts it to whole-space integrability.
-/

namespace OMA.S_mo_152672.Spine

open OMA.S_mo_152672
open MeasureTheory
open scoped ENNReal ContDiff

variable {d : ℕ}
abbrev EucS04h (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Whole-space integrability follows from integrability on K when the
function vanishes outside K. -/
theorem integrable_of_integrableOn_support_subset
    {K : Set (EucS04h d)} {f : EucS04h d → ℝ}
    (hK : IntegrableOn f K (volume : Measure (EucS04h d)))
    (hsupp : Function.support f ⊆ K) :
    Integrable f (volume : Measure (EucS04h d)) := by
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hK

/-- S04c's three integrability assumptions are consequences of local
Sobolev data once the coefficient-side L-infinity and support conditions
are supplied. -/
theorem firstOrderWeakProduct_integrability_of_InWkpLoc
    {Ω : Set (EucS04h d)} {k : ℕ} {p : ℝ≥0∞}
    {u : EucS04h d → ℝ}
    {D : (Fin d → ℕ) → EucS04h d → ℝ}
    (hSob : InWkpLoc Ω k p u D)
    (hk : 1 ≤ k) (hp : 1 ≤ p)
    {K : Set (EucS04h d)}
    (hKcompact : IsCompact K) (hKinside : K ⊆ Ω)
    [IsFiniteMeasure ((volume : Measure (EucS04h d)).restrict K)]
    {χ φ : EucS04h d → ℝ} (i : Fin d)
    (hcoeffA : MemLp (fun x => partialDeriv i χ x * φ x) ∞
      ((volume : Measure (EucS04h d)).restrict K))
    (hcoeffB : MemLp (fun x => χ x * partialDeriv i φ x) ∞
      ((volume : Measure (EucS04h d)).restrict K))
    (hcoeffC : MemLp (fun x => χ x * φ x) ∞
      ((volume : Measure (EucS04h d)).restrict K))
    (hsuppA : Function.support
      (fun x => u x * (partialDeriv i χ x * φ x)) ⊆ K)
    (hsuppB : Function.support
      (fun x => u x * (χ x * partialDeriv i φ x)) ⊆ K)
    (hsuppC : Function.support
      (fun x => D (Pi.single i 1) x * (χ x * φ x)) ⊆ K) :
    Integrable (fun x => u x * (partialDeriv i χ x * φ x))
        (volume : Measure (EucS04h d)) ∧
    Integrable (fun x => u x * (χ x * partialDeriv i φ x))
        (volume : Measure (EucS04h d)) ∧
    Integrable (fun x => D (Pi.single i 1) x * (χ x * φ x))
        (volume : Measure (EucS04h d)) := by
  have hU : MemLp u p ((volume : Measure (EucS04h d)).restrict K) := by
    simpa [hSob.1] using (hSob.2 0 (by simp)).2 K hKcompact hKinside
  have hG : MemLp (D (Pi.single i 1)) p
      ((volume : Measure (EucS04h d)).restrict K) := by
    exact (hSob.2 (Pi.single i 1) (by simp [hk])).2 K hKcompact hKinside
  have hAon : IntegrableOn
      (fun x => u x * (partialDeriv i χ x * φ x)) K
      (volume : Measure (EucS04h d)) := by
    change Integrable (fun x => u x * (partialDeriv i χ x * φ x))
      (volume.restrict K)
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (localizedTerm_integrable (p := p) (a := fun x => partialDeriv i χ x * φ x)
        (f := u) hp hU hcoeffA)
  have hBon : IntegrableOn
      (fun x => u x * (χ x * partialDeriv i φ x)) K
      (volume : Measure (EucS04h d)) := by
    change Integrable (fun x => u x * (χ x * partialDeriv i φ x))
      (volume.restrict K)
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (localizedTerm_integrable (p := p) (a := fun x => χ x * partialDeriv i φ x)
        (f := u) hp hU hcoeffB)
  have hCon : IntegrableOn
      (fun x => D (Pi.single i 1) x * (χ x * φ x)) K
      (volume : Measure (EucS04h d)) := by
    change Integrable (fun x => D (Pi.single i 1) x * (χ x * φ x))
      (volume.restrict K)
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (localizedTerm_integrable (p := p) (a := fun x => χ x * φ x)
        (f := D (Pi.single i 1)) hp hG hcoeffC)
  exact ⟨integrable_of_integrableOn_support_subset hAon hsuppA,
    integrable_of_integrableOn_support_subset hBon hsuppB,
    integrable_of_integrableOn_support_subset hCon hsuppC⟩

end OMA.S_mo_152672.Spine
