import EmporerAllDimensions.Spine.MixedEnergy
import EmporerAllDimensions.Spine.MixedSynthesis

/-!
Downstream of EmporerAllDimensions.main. This prefix keeps the weighted cell
inverse and the pointwise Fourier–sinc sum separate from the open identification
of the mixed physical Fourier transform. In particular no smoothness, divergence
or recovery conclusion is inferred from pointwise uniqueness alone.
-/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.MixedPrefix

open MeasureTheory MixedEnergy MixedSynthesis
open scoped BigOperators

variable {a b : ℕ}

#check MixedMeasure.cells_preserving
#check MixedParseval.cell_parseval
#check MixedParseval.cell_series
#check MixedParseval.cell_surjective
#check MixedCells.compare_powers
#check MixedEnergy.total_bounds
#check MixedEnergy.tendsto_iff
#check MixedPackets.wave_parseval
#check MixedSynthesis.uniform_tails

/-- Two realizations from (R1) and (R2) alone. The cell data are unique
up to a null set in each cell. The real periodic lift is unique pointwise. -/
theorem realizations (A : Coeff a b) (hl : AllLevels A) (hr : Hermitian A) :
    (∃ B : Spectra a b, InCells a b B ∧ FiniteEnergy a b B ∧ coordinates a b B = A ∧
      ∀ C : Spectra a b, InCells a b C → coordinates a b C = A →
        ∀ i k, B i k =ᵐ[volume.restrict (cube b)] C i k) ∧
    (∃! u : Lift a b, Represents a b A u ∧
      ∀ x (j : Fin a), u (x + Pi.single (Fin.castAdd b j) 1) = u x) := by
  obtain ⟨B,hB,hE,he⟩ := (weighted_range A).mp hl
  exact ⟨⟨B,hB,hE,he,fun _ hC hc => unique_rows a b hB hC (he.trans hc.symm)⟩,
    representative A hl hr⟩

/-- The remaining physical obligations. The forward transform needs the
level and divergence estimates, integrability and inversion. Reality and
normalization are discharged here. On the inverse side the representative
and the spectral rows are supplied to the remaining comparison proof. -/
theorem range_of_physical_comparison
    (forward : ∀ u, PhysicalCore a b u →
      (∀ i p, IntegrableOn (integrand a b u i p) (strip a b)) ∧
      AllLevels (analysis a b u) ∧ Transverse (analysis a b u) ∧
      Represents a b (analysis a b u) u)
    (inverse : ∀ (A : Coeff a b) (B : Spectra a b) (u : Lift a b),
      Admissible A → InCells a b B → FiniteEnergy a b B → coordinates a b B = A →
      Represents a b A u →
      (∀ x (j : Fin a), u (x + Pi.single (Fin.castAdd b j) 1) = u x) →
      PhysicalCore a b u ∧ analysis a b u = A) :
    MixedRange a b := by
  apply mixedRange_of_inverse
  · intro u hu
    obtain ⟨hi,hl,ht,hs⟩ := forward u hu
    exact ⟨hi, ⟨hl, analysis_reality a b u, ht, analysis_mean a b u hu⟩, hs⟩
  · intro A hA
    obtain ⟨⟨B,hB,hE,he,_⟩, ⟨u,⟨hu,hp⟩,_⟩⟩ := realizations A hA.1 hA.2.1
    exact ⟨u, inverse A B u hA hB hE he hu hp⟩

end EmporerAllDimensions.MixedPrefix
end
