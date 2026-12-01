import Spine.M06.ScalarDecay
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! E06.01/02/04/05/07: the actual frozen normal-flow equation implies
the differential and convergence estimates under its finite packet premise.
Existence of a canonical global orbit is retained as in GGH.lean. -/

namespace AttackOnStokes
open Filter Set
open scoped Topology InnerProductSpace
noncomputable section

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem normalFlow_pointwise (graph : X → Y) (y : Y) (seed : X)
    (U : ℝ → X) (hg : ContDiff ℝ 2 graph)
    (hf : IsCandidateOneNormalFlow graph y seed U)
    (t : ℝ) (ht : 0 ≤ t) :
    let r := graph (U t) - y
    let L := fderiv ℝ graph (U t)
    ∃ d : ℝ, 0 ≤ d ∧
      HasDerivAt U (deriv U t) t ∧
      ‖deriv U t‖ ≤ ‖r‖ / 2 ∧
      HasDerivAt (fun q => ‖graph (U q) - y‖ ^ 2)
        (-2 * d / (1 + ‖r‖)) t ∧
      (∀ h : X, packetScore L r h ≤ d) := by
  dsimp only
  let r := graph (U t) - y
  let L := fderiv ℝ graph (U t)
  obtain ⟨z, hz, hU⟩ := hf.2 t ht
  change L (L.adjoint z) + z = r at hz
  change HasDerivAt U (-((1 + ‖r‖)⁻¹ • L.adjoint z)) t at hU
  let d := ⟪r, L (L.adjoint z)⟫_ℝ
  have hd : 0 ≤ d := by
    dsimp [d]
    rw [normalEquation_mass L r z hz]
    positivity
  have hder : HasDerivAt U (deriv U t) t := by
    rw [hU.deriv]
    exact hU
  have hs : ‖deriv U t‖ ≤ ‖r‖ / 2 := by
    rw [hU.deriv, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ 1 + ‖r‖))]
    have hi : (1 + ‖r‖)⁻¹ ≤ 1 := by
      rw [← one_div]
      apply (div_le_iff₀ (by positivity : 0 < 1 + ‖r‖)).2
      linarith [norm_nonneg r]
    calc
      (1 + ‖r‖)⁻¹ * ‖L.adjoint z‖ ≤ 1 * ‖L.adjoint z‖ :=
        mul_le_mul_of_nonneg_right hi (norm_nonneg _)
      _ ≤ ‖r‖ / 2 := by simpa using normalEquation_halfBound L r z hz
  have hgraph : HasFDerivAt graph L (U t) :=
    (hg.differentiable (by norm_num) (U t)).hasFDerivAt
  have hr : HasDerivAt (fun q => graph (U q) - y)
      (L (-((1 + ‖r‖)⁻¹ • L.adjoint z))) t := by
    exact (hgraph.comp_hasDerivAt t hU).sub_const y
  have henergy : HasDerivAt (fun q => ‖graph (U q) - y‖ ^ 2)
      (-2 * d / (1 + ‖r‖)) t := by
    convert hr.norm_sq using 1 <;> try rfl
    change -2 * d / (1 + ‖r‖) =
      2 * ⟪r, L (-((1 + ‖r‖)⁻¹ • L.adjoint z))⟫_ℝ
    rw [map_neg, map_smul, inner_neg_right, real_inner_smul_right]
    dsimp [d]
    ring
  exact ⟨d, hd, hder, hs, henergy, fun h => packetScore_le_normalMass L r z h hz⟩

/-- The actual packet floor and flow imply the target is hit.
    Native uniqueness is not needed for this abstract existence theorem. -/
theorem finiteGramCoercivity_targetHit (graph : X → Y) (y : Y)
    (seed : X) (U : ℝ → X) (libraries : ℕ → TangentLibrary X)
    (hg : ContDiff ℝ 2 graph)
    (hf : IsCandidateOneNormalFlow graph y seed U)
    (hp : CandidateOneFiniteGramPremise graph y U libraries) :
    ∃ x : X, graph x = y := by
  obtain ⟨η, hη, _, hp⟩ := hp
  let r : ℝ → Y := fun t => graph (U t) - y
  let E : ℝ → ℝ := fun t => ‖r t‖ ^ 2
  let K : ℝ := ‖r 0‖
  let α : ℝ := η / (1 + K)
  have hK : 0 ≤ K := norm_nonneg _
  have hα : 0 < α := div_pos hη (by positivity)
  have hlaw (t : ℝ) (ht : 0 ≤ t) :
      ∃ d : ℝ, 0 ≤ d ∧ η * E t ≤ d ∧
        HasDerivAt U (deriv U t) t ∧
        ‖deriv U t‖ ≤ ‖r t‖ / 2 ∧
        HasDerivAt E (-2 * d / (1 + ‖r t‖)) t := by
    obtain ⟨d, hd, hu, hs, he, hj⟩ := normalFlow_pointwise graph y seed U hg hf t ht
    obtain ⟨m, c, hc⟩ := hp t ht
    have hfloor : η * E t ≤ d := hc.trans (hj ((libraries m).correction c))
    exact ⟨d, hd, hfloor, hu, hs, he⟩
  have hE (t : ℝ) (ht : 0 ≤ t) : DifferentiableAt ℝ E t := by
    obtain ⟨d, _, _, _, _, he⟩ := hlaw t ht
    exact he.differentiableAt
  have hanti : AntitoneOn E (Ici (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    · intro t ht
      exact (hE t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hE t (interior_subset ht)).differentiableWithinAt
    · intro t ht
      obtain ⟨d, hd, _, _, _, he⟩ := hlaw t (interior_subset ht)
      rw [he.deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hR (t : ℝ) (ht : 0 ≤ t) : ‖r t‖ ≤ K := by
    apply nonneg_le_of_sq_le_real (norm_nonneg _) hK
    exact hanti (show (0 : ℝ) ∈ Ici 0 from le_rfl)
      (show t ∈ Ici 0 from ht) ht
  have hdecay (t : ℝ) (ht : 0 ≤ t) : deriv E t ≤ -(2 * α) * E t := by
    obtain ⟨d, _, hd, _, _, he⟩ := hlaw t ht
    rw [he.deriv]
    have hq : (1 + ‖r t‖) / (1 + K) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < 1 + K)).2
      linarith [hR t ht]
    have hcoef : α * (1 + ‖r t‖) ≤ η := by
      calc
        α * (1 + ‖r t‖) = η * ((1 + ‖r t‖) / (1 + K)) := by
          dsimp [α]
          ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left hq hη.le
        _ = η := mul_one _
    have hmul := (mul_le_mul_of_nonneg_right hcoef (show 0 ≤ E t from sq_nonneg _)).trans hd
    apply (div_le_iff₀ (by positivity : 0 < 1 + ‖r t‖)).2
    nlinarith only [hmul]
  have he := scalarDecay_of_deriv_le E (2 * α) hE hdecay
  have hres (t : ℝ) (ht : 0 ≤ t) :
      ‖r t‖ ≤ K * Real.exp (-α * t) := by
    apply nonneg_le_of_sq_le_real (norm_nonneg _) (by positivity)
    calc
      ‖r t‖ ^ 2 = E t := rfl
      _ ≤ E 0 * Real.exp (-(2 * α) * t) := he t ht
      _ = (K * Real.exp (-α * t)) ^ 2 := by
        rw [show -(2 * α) * t = (-α * t) + (-α * t) by ring, Real.exp_add]
        dsimp [K, E]
        ring
  apply targetHit_of_exponentialBounds graph y U K α hK hα hg.continuous
  · intro t ht
    obtain ⟨d, _, _, hu, _, _⟩ := hlaw t ht
    exact hu
  · exact hres
  · intro t ht
    obtain ⟨d, _, _, _, hs, _⟩ := hlaw t ht
    have hh := hres t ht
    nlinarith only [hs, hh]

end
end AttackOnStokes
