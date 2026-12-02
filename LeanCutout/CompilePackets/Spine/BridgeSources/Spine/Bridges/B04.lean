import Spine.Bridges.Prelude
import Spine.M04.DualGP

/-! # B04 · Dual Gram operators

Implementation brief: Spine/bridges/B04.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B04

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]


/-- The four Penrose identities characterize the Moore–Penrose inverse on real Hilbert spaces. -/
def IsPenroseInverse (A : X →L[ℝ] Y) (D : Y →L[ℝ] X) : Prop :=
  (∀ x, A (D (A x)) = A x) ∧ (∀ y, D (A (D y)) = D y) ∧
    (A.comp D).adjoint = A.comp D ∧ (D.comp A).adjoint = D.comp A

/-- All four operators and the finite coordinates belong to this particular L and library. -/
def conclusion {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] [FiniteDimensional ℝ K] (i : K →ₗᵢ[ℝ] X)
    (L : X →L[ℝ] Y) (dagger : Y →L[ℝ] X)
    (Gdag QG QH Pker : Y →L[ℝ] Y) (Cdag invShift : K →L[ℝ] K)
    (r z : Y) (ρ : ℝ) : Prop :=
  let G := L.comp L.adjoint
  let H := dagger.adjoint.comp dagger
  let Ξ := L.comp i.toContinuousLinearMap
  let C := Ξ.adjoint.comp Ξ
  let b := Ξ.adjoint r
  let moments := fun n : ℕ => ∑ j ∈ Finset.range n, ⟪r, (QH^[j+1]) r⟫_ℝ
  IsClosed (Set.range L) → IsPenroseInverse L dagger → IsPenroseInverse G Gdag →
  IsPenroseInverse C Cdag →
  (∀ c, invShift (c + C c) = c ∧ invShift c + C (invShift c) = c) →
  (∀ y, G (Pker y) = 0 ∧ ∀ k, G k = 0 → ⟪y - Pker y, k⟫_ℝ = 0) →
  (∀ y, QG (y + L (L.adjoint y)) = L (L.adjoint y)) →
  (∀ y, QH (y + H y) = H y) →
  H = Gdag ∧ (∀ y, QG y + QH y + Pker y = y) ∧
    (‖r‖ ^ 2 - ⟪b, Cdag b⟫_ℝ) + ⟪b, invShift b⟫_ℝ + ⟪b, Cdag (invShift b)⟫_ℝ = ‖r‖ ^ 2 ∧
    (L (L.adjoint z) + z = r →
      ⟪r, QG r⟫_ℝ = ‖L (L.adjoint z)‖ ^ 2 + ‖L.adjoint z‖ ^ 2) ∧
    Filter.Tendsto moments Filter.atTop (nhds (‖dagger r‖ ^ 2)) ∧
    (‖QH‖ ≤ ρ → ρ < 1 → ∀ n, moments n ≤ ‖dagger r‖ ^ 2 ∧
      ‖dagger r‖ ^ 2 ≤ moments n + ‖r‖ ^ 2 * ρ ^ (n + 1) / (1 - ρ))

end

end AttackOnStokes.Bridges.B04
