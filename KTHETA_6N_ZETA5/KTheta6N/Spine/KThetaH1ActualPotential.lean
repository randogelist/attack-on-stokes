import KTheta6N.Spine.KThetaH1BlocksFromMo

/-!
Exact frozen comparison-potential definitions and a conditional assembly.

UNCOMPILED CANDIDATE. The per-arc estimate below is still a hypothesis.
No global potential cap, scalar cap, or H1 endpoint is proved here. The
candidate and all imported adapters require the user's external Lean build
and theorem-level audit; no local Lean execution has occurred.
-/

open MeasureTheory
open scoped BigOperators

namespace KTheta.H1ActualPotential
noncomputable section

/-- Normalized logarithmic potential of the actual j-th KTheta arc. -/
def arcPotential (j : Fin 10) (z : ℝ) : ℝ :=
  (2*Real.pi)⁻¹ * ∫ θ in (0:ℝ)..2*Real.pi,
    Real.log ‖(z : ℂ) -
      (((MoEnergyAmend.comparisonRadius j)^2 / 2 *
        (1 + Real.cos θ) : ℝ) : ℂ)‖

/-- The weighted potential of exactly the ten frozen comparison arcs. -/
def comparisonPotential (z : ℝ) : ℝ :=
  ∑ j : Fin 10, MoEnergyAmend.comparisonMass j * arcPotential j z

/-- Candidate reduction to the one missing per-arc smoothing inequality,
now stated for the actual normalized frozen arc potentials. -/
theorem block_certificate_of_arc_smoothing
    (n : ℕ) (hn : 0 < n) (x : Fin (6*n) → ℝ)
    (hd : (Matrix.vandermonde (fun j => (x j)^2)).det ≠ 0)
    (hlocal : ∀ (i : Fin (6*n)) (j : Fin 10),
      FirstEnergy.probabilityPairInt
          (MoEnergyAmend.atomCurve n x (H1ActualBlocks.radius n))
          SecondEnergy.logKernel (Sum.inl i) (Sum.inr j) ≤
        arcPotential j ((x i)^2) +
          (3 / (8*(n:ℝ))) / MoEnergyAmend.comparisonRadius j) :
    H1ActualBlocks.BlockCertificate n x comparisonPotential
      H1ComparisonSectionTransfer.triangularComparisonEnergy := by
  have hpot : comparisonPotential =
      H1CrossJensenThree.weightedPotential arcPotential := by
    funext z
    rfl
  rw [hpot]
  exact H1BlocksFromMo.certificate_of_arcwise_smoothing n hn x arcPotential hd hlocal

end
end KTheta.H1ActualPotential
