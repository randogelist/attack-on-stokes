import Spine.Bridges.Prelude
import Spine.M04.DualGP
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # B05 · Finite variational packet

Implementation brief: Spine/bridges/B05.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B05

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]


/-- The finite optimizer exists for every residual. A full normal-equation solution
is needed only to compare its score with the ambient normal mass. -/
def conclusion {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] [FiniteDimensional ℝ K] (i : K →ₗᵢ[ℝ] X)
    (L : X →L[ℝ] Y) (r z : Y) : Prop :=
  let Ξ := L.comp i.toContinuousLinearMap
  let b := Ξ.adjoint r
  (∃! cStar : K, cStar + Ξ.adjoint (Ξ cStar) = b) ∧
    (∀ cStar : K, cStar + Ξ.adjoint (Ξ cStar) = b →
      packetScore L r (i cStar) = ⟪b, cStar⟫_ℝ ∧
      ∀ c : K, packetScore L r (i cStar) - packetScore L r (i c) =
        ‖c - cStar‖ ^ 2 + ‖Ξ (c - cStar)‖ ^ 2) ∧
    (L (L.adjoint z) + z = r →
      ∀ c : K, packetScore L r (i c) ≤ ⟪r, L (L.adjoint z)⟫_ℝ)

/-- Positivity of the shift gives injectivity, and finite dimension gives surjectivity. -/
theorem shiftedGram_unique {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] [FiniteDimensional ℝ K] (Ξ : K →L[ℝ] Y) (b : K) :
    ∃! c : K, c + Ξ.adjoint (Ξ c) = b := by
  let S : K →ₗ[ℝ] K := LinearMap.id + Ξ.adjoint.toLinearMap.comp Ξ.toLinearMap
  have trivialKernel (c : K) (hc : S c = 0) : c = 0 := by
    change c + Ξ.adjoint (Ξ c) = 0 at hc
    have h := congrArg (fun x : K => ⟪x, c⟫_ℝ) hc
    change ⟪c + Ξ.adjoint (Ξ c), c⟫_ℝ = ⟪(0 : K), c⟫_ℝ at h
    rw [inner_add_left, Ξ.adjoint_inner_left, inner_zero_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    apply norm_eq_zero.mp
    nlinarith only [h, norm_nonneg c, sq_nonneg ‖Ξ c‖]
  have hinj : Function.Injective S := by
    intro x y heq
    apply sub_eq_zero.mp
    apply trivialKernel
    rw [map_sub, heq, sub_self]
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.mp hinj) b
  refine ⟨c, hc, ?_⟩
  intro d hd
  exact hinj (hd.trans hc.symm)

/-- In finite coordinates the squared distance to the optimizer is exactly the lost score. -/
theorem ofFiniteLibrary {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] [FiniteDimensional ℝ K] (i : K →ₗᵢ[ℝ] X)
    (L : X →L[ℝ] Y) (r z : Y) : conclusion i L r z := by
  let Ξ := L.comp i.toContinuousLinearMap
  have score (c : K) : packetScore L r (i c) = packetScore Ξ r c := by
    simp [packetScore, Ξ]
  refine ⟨shiftedGram_unique Ξ (Ξ.adjoint r), ?_, ?_⟩
  · intro cStar hc
    change cStar + Ξ.adjoint (Ξ cStar) = Ξ.adjoint r at hc
    let w := r - Ξ cStar
    have hw : Ξ.adjoint w = cStar := by
      change Ξ.adjoint (r - Ξ cStar) = cStar
      rw [map_sub, ← hc]
      abel
    have hz : Ξ (Ξ.adjoint w) + w = r := by
      rw [hw]
      dsimp [w]
      abel
    have optimum := packetScore_optimum Ξ r w hz
    rw [hw] at optimum
    constructor
    · rw [score, optimum]
      exact (Ξ.adjoint_inner_left cStar r).symm
    · intro c
      have gap := packetScore_completion Ξ r w c hz
      rw [hw] at gap
      rw [score, score, optimum]
      linarith only [gap]
  · intro hz c
    exact packetScore_le_normalMass L r z (i c) hz

/-- The score of a supplied correction already transfers to the native normal mass. -/
theorem normalMass_of_libraryScore (L : X →L[ℝ] Y) (r z : Y) (h : X) (η : ℝ)
    (hz : L (L.adjoint z) + z = r) (score : η * ‖r‖ ^ 2 ≤ packetScore L r h) :
    η * ‖r‖ ^ 2 ≤ ⟪r, L (L.adjoint z)⟫_ℝ :=
  score.trans (packetScore_le_normalMass L r z h hz)

theorem score_eq_max_iff {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] [FiniteDimensional ℝ K] (i : K →ₗᵢ[ℝ] X)
    (L : X →L[ℝ] Y) (r : Y) (c cStar : K)
    (hc : cStar + (L.comp i.toContinuousLinearMap).adjoint (L (i cStar)) =
      (L.comp i.toContinuousLinearMap).adjoint r) :
    packetScore L r (i c) = packetScore L r (i cStar) ↔ c = cStar := by
  have loss := ((ofFiniteLibrary i L r (0 : Y)).2.1 cStar hc).2 c
  constructor
  · intro heq
    have hnorm : ‖c - cStar‖ = 0 := by
      rw [heq, sub_self] at loss
      nlinarith only [loss, norm_nonneg (c - cStar), sq_nonneg ‖L (i (c - cStar))‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl
    rfl

end

end AttackOnStokes.Bridges.B05
