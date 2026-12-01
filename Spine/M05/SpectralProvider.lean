import Spine.M03.FinitePacket
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! M05 finite HVR/QQRH mass-floor provider.
The finite moment representation MUST equal the actual normal mass.
The full spectral theorem / native finite calibration and uniform floor are
not proved here. This provider is not needed for the direct packet route. -/

namespace AttackOnStokes
open scoped InnerProductSpace BigOperators
noncomputable section

/-- Finite nonnegative moment packet, normalized to the actual residual
mass and the actual tangent GP first moment. -/
structure FiniteSpectralMassPacket (δ θ residualSq mass : ℝ) where
  size : ℕ
  node : Fin size → ℝ
  weight : Fin size → ℝ
  hot : Finset (Fin size)
  node_nonneg : ∀ i, 0 ≤ node i
  node_le_one : ∀ i, node i ≤ 1
  weight_nonneg : ∀ i, 0 ≤ weight i
  mass_normalization : (∑ i, weight i) = residualSq
  hot_node_floor : ∀ i ∈ hot, δ ≤ node i
  hot_mass_floor : θ * residualSq ≤ ∑ i ∈ hot, weight i
  moment_calibration : (∑ i, node i * weight i) = mass

theorem finiteSpectralMass_floor (δ θ residualSq mass : ℝ)
    (hδ : 0 ≤ δ) (p : FiniteSpectralMassPacket δ θ residualSq mass) :
    δ * θ * residualSq ≤ mass := by
  classical
  calc
    δ * θ * residualSq = δ * (θ * residualSq) := by ring
    _ ≤ δ * (∑ i ∈ p.hot, p.weight i) :=
      mul_le_mul_of_nonneg_left p.hot_mass_floor hδ
    _ = ∑ i ∈ p.hot, δ * p.weight i := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ p.hot, p.node i * p.weight i := by
      exact Finset.sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_right (p.hot_node_floor i hi) (p.weight_nonneg i))
    _ ≤ ∑ i, p.node i * p.weight i := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ p.hot)
        (fun i _ _ => mul_nonneg (p.node_nonneg i) (p.weight_nonneg i))
    _ = mass := p.moment_calibration

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Uniform finite spectral packet and quantitative finite-library tail.
The calibration refers to the same actual L and residual at every time. -/
def CandidateOneSpectralTailPremise (graph : X → Y) (y : Y)
    (U : ℝ → X) (libraries : ℕ → TangentLibrary X) : Prop :=
  ∃ δ θ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < θ ∧ θ ≤ 1 ∧
    ∀ t : ℝ, 0 ≤ t →
      let L := fderiv ℝ graph (U t)
      let r := graph (U t) - y
      ∃ z : Y, L (L.adjoint z) + z = r ∧
        Nonempty (FiniteSpectralMassPacket δ θ (‖r‖ ^ 2)
          ⟪r, L (L.adjoint z)⟫_ℝ) ∧
        ∃ (m : ℕ) (c : Fin (libraries m).size → ℝ),
          ‖(libraries m).correction c - L.adjoint z‖ ^ 2 +
          ‖L ((libraries m).correction c - L.adjoint z)‖ ^ 2 ≤
            (δ * θ / 2) * ‖r‖ ^ 2

/-- The spectral provider really produces the frozen finite-Gram premise,
rather than replacing it with an uncalibrated scalar hypothesis. -/
theorem finiteGram_of_spectralTail (graph : X → Y) (y : Y)
    (U : ℝ → X) (libraries : ℕ → TangentLibrary X)
    (h : CandidateOneSpectralTailPremise graph y U libraries) :
    CandidateOneFiniteGramPremise graph y U libraries := by
  obtain ⟨δ, θ, hd, hd1, ht, ht1, hs⟩ := h
  let η : ℝ := δ * θ / 2
  have hη : 0 < η := div_pos (mul_pos hd ht) (by norm_num)
  have hη1 : η ≤ 1 := by
    have hh : δ * θ ≤ (1 : ℝ) * 1 :=
      mul_le_mul hd1 ht1 ht.le (by norm_num)
    dsimp [η]
    linarith
  refine ⟨η, hη, hη1, ?_⟩
  intro t htime
  let L := fderiv ℝ graph (U t)
  let r := graph (U t) - y
  obtain ⟨z, hz, hp, m, c, htail⟩ := hs t htime
  obtain ⟨p⟩ := hp
  refine ⟨m, c, ?_⟩
  change η * ‖r‖ ^ 2 ≤ packetScore L r ((libraries m).correction c)
  apply finitePacket_of_resolvent_tail L r z (libraries m) c η hz
  · have hm := finiteSpectralMass_floor δ θ (‖r‖ ^ 2)
      ⟪r, L (L.adjoint z)⟫_ℝ hd.le p
    dsimp [η]
    nlinarith only [hm]
  · exact htail

end
end AttackOnStokes
