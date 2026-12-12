import KTheta6N.Spine.KThetaH1ActualPotential

/-!
Narrow interface for the frozen per-arc smoothing proposition. This definition
reproduces the statement in KThetaH1RemainingAnalytic without importing the
unrelated scalar-cap development. Candidate, not compiled or audited.
-/

open Filter
namespace KTheta.CLOSE07Arcwise
noncomputable section

def ArcwiseSmoothing : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ x : Fin (6*n) → ℝ,
    (∀ i, 0 < x i) →
    (Matrix.vandermonde (fun j => (x j)^2)).det ≠ 0 →
    ∀ (i : Fin (6*n)) (j : Fin 10),
      FirstEnergy.probabilityPairInt
          (MoEnergyAmend.atomCurve n x (H1ActualBlocks.radius n))
          SecondEnergy.logKernel (Sum.inl i) (Sum.inr j) ≤
        H1ActualPotential.arcPotential j ((x i)^2) +
          (3 / (8*(n:ℝ))) / MoEnergyAmend.comparisonRadius j

end
end KTheta.CLOSE07Arcwise
