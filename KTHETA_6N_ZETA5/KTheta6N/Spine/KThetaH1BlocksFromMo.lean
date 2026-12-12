import KTheta6N.Spine.KThetaH1AllPairsFromMo
import KTheta6N.Spine.KThetaH1NodeOffDiagonal
import KTheta6N.Spine.KThetaH1ComparisonSectionsFromMo
import KTheta6N.Spine.KThetaH1ActualBlocks
import KTheta6N.Spine.KThetaH1CrossJensenThree

/-!
Candidate assembly for the exact KTheta H1 energy blocks.

UNCOMPILED: no Lean execution or theorem-level axiom audit has occurred.
The imports include Mo source whose Lean 4.33.0 compatibility has not been
verified. The cross-block estimate remains an explicit hypothesis. This file
does not assert H1, the global potential bound, or the scalar energy cap.
-/

open MeasureTheory
open scoped BigOperators

namespace KTheta.H1BlocksFromMo
noncomputable section

/-- Once the actual cross estimate is supplied, the candidate Mo adapters
provide the remaining four fields of the actual block certificate. -/
theorem certificate_of_cross_upper
    (n : ℕ) (hn : 0 < n) (x : Fin (6*n) → ℝ) (U : ℝ → ℝ)
    (hd : (Matrix.vandermonde (fun j => (x j)^2)).det ≠ 0)
    (hcross : 8*(n:ℝ) * SecondEnergy.nodeComparisonBlock n x
      (H1ActualBlocks.radius n) ≤ (∑ i, U ((x i)^2)) + (189/40 : ℝ)) :
    H1ActualBlocks.BlockCertificate n x U
      H1ComparisonSectionTransfer.triangularComparisonEnergy := by
  have heps : 0 < H1ActualBlocks.radius n :=
    H1NodeDiagonal.frozen_radius_pos n hn
  have hpair : ∀ k l, Integrable
      (fun p : ℝ × ℝ => Real.log ‖
        MoEnergyAmend.atomCurve n x (H1ActualBlocks.radius n) k p.1 -
        MoEnergyAmend.atomCurve n x (H1ActualBlocks.radius n) l p.2‖)
      (Stage3.Arch.ZeroMass.μcirc.prod Stage3.Arch.ZeroMass.μcirc) := by
    intro k l
    exact H1AllPairsFromMo.atom_pair_integrable n x heps k l
  have hcomparison : H1ComparisonSectionTransfer.ComparisonPairsIntegrable
      n x (H1ActualBlocks.radius n) := by
    intro i j
    simpa only [SecondEnergy.logKernel] using hpair (Sum.inr i) (Sum.inr j)
  refine ⟨hpair, ?_, ?_, hcross, ?_⟩
  · intro k l
    exact H1AllPairNoncollision.all_atom_pairs_ae_ne n x
      (H1ActualBlocks.radius n) heps.ne' k l
  · exact H1NodeOffDiagonal.frozen_node_lower_of_pair_integrable n hn x hd
      (fun i j => hpair (Sum.inl i) (Sum.inl j))
  · exact le_of_eq
      (H1ComparisonSectionsFromMo.comparisonBlock_eq_triangular_of_integrable
        n x (H1ActualBlocks.radius n) hcomparison).symm

/-- The actual frozen node and comparison candidates reduce the pointwise
interaction estimate to the still-explicit cross-block upper estimate. -/
theorem pointwise_interaction_of_cross_upper
    (n : ℕ) (hn : 0 < n) (x : Fin (6*n) → ℝ) (U : ℝ → ℝ)
    (hd : (Matrix.vandermonde (fun j => (x j)^2)).det ≠ 0)
    (hcross : 8*(n:ℝ) * SecondEnergy.nodeComparisonBlock n x
      (H1ActualBlocks.radius n) ≤ (∑ i, U ((x i)^2)) + (189/40 : ℝ)) :
    2 * Real.log (Matrix.vandermonde (fun j => (x j)^2)).det ≤
      16*(n:ℝ)*(∑ i, U ((x i)^2)) -
        64*(n:ℝ)^2*H1ComparisonSectionTransfer.triangularComparisonEnergy +
        12*(n:ℝ)*Real.log (8*(n:ℝ)) + 76*(n:ℝ) := by
  exact H1ActualBlocks.pointwise_unscaled_of_actual_blocks n hn x U _
    (certificate_of_cross_upper n hn x U hd hcross)

/-- A per-arc smoothing estimate is sufficient for the actual frozen block
certificate. The functions `u` and the estimates are explicit inputs: this
statement does not identify them with the actual arcsine potentials. -/
theorem certificate_of_arcwise_smoothing
    (n : ℕ) (hn : 0 < n) (x : Fin (6*n) → ℝ)
    (u : Fin 10 → ℝ → ℝ)
    (hd : (Matrix.vandermonde (fun j => (x j)^2)).det ≠ 0)
    (hpair : ∀ (i : Fin (6*n)) (j : Fin 10),
      FirstEnergy.probabilityPairInt
          (MoEnergyAmend.atomCurve n x (H1ActualBlocks.radius n))
          SecondEnergy.logKernel (Sum.inl i) (Sum.inr j) ≤
        u j ((x i)^2) +
          (3 / (8*(n:ℝ))) / MoEnergyAmend.comparisonRadius j) :
    H1ActualBlocks.BlockCertificate n x
      (H1CrossJensenThree.weightedPotential u)
      H1ComparisonSectionTransfer.triangularComparisonEnergy := by
  apply certificate_of_cross_upper n hn x _ hd
  exact H1CrossJensenThree.cross_upper_of_arcwise_smoothing n hn x u
    (H1ActualBlocks.radius n) hpair

end
end KTheta.H1BlocksFromMo
