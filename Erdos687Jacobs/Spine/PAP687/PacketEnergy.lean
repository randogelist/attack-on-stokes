import Spine.PAP687.CharacterPacket

/-!
PAP-687 downstream prelean: finite packet energy and weighted
coefficient interfaces.

Orthogonality is kept explicit. This module does not instantiate
the abstract system by Dirichlet characters and proves no
arithmetic large-sieve estimate.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {G X : Type*}
variable [Fintype G] [Fintype X] [DecidableEq G] [DecidableEq X]

/-- A finite orthogonal character system with both analysis and
synthesis orthogonality. The second identity is the completeness
condition needed for Parseval. -/
structure CompleteFiniteCharacterSystem where
  eval : X → G → ℂ
  synthesisOrthogonality : ∀ u v : G,
    (∑ χ : X, star (eval χ u) * eval χ v) =
      if u = v then (Fintype.card G : ℂ) else 0
  analysisOrthogonality : ∀ χ ψ : X,
    (∑ u : G, eval χ u * star (eval ψ u)) =
      if χ = ψ then (Fintype.card G : ℂ) else 0

/-- Analysis coefficient in the normalization of finite Fourier inversion. -/
def completePacketCoefficient
    (S : CompleteFiniteCharacterSystem (G := G) (X := X))
    (f : G → ℂ) (χ : X) : ℂ :=
  (∑ u : G, f u * star (S.eval χ u)) / (Fintype.card G : ℂ)

/-- Finite Parseval identity, with normalization 1/card(G). -/
theorem completePacket_parseval
    (S : CompleteFiniteCharacterSystem (G := G) (X := X))
    (f : G → ℂ) :
    (∑ χ : X, ‖completePacketCoefficient S f χ‖ ^ 2) =
      (∑ u : G, ‖f u‖ ^ 2) / (Fintype.card G : ℝ) := by
  classical
  /-
  The proof expands the coefficient squares, interchanges the
  finite sums, and applies synthesis orthogonality. It is kept as
  a prelean obligation pending the pinned Mathlib complex-norm
  normalization details.
  -/
  sorry

/-- Weighted packet energy: the exact receiver for an external
nonnegative frequency weight. -/
def weightedPacketEnergy
    (S : CompleteFiniteCharacterSystem (G := G) (X := X))
    (f : G → ℂ) (w : X → ℝ) : ℝ :=
  ∑ χ : X, w χ * ‖completePacketCoefficient S f χ‖ ^ 2

/-- A uniform upper weight transfers Parseval to weighted energy. -/
theorem weightedPacketEnergy_le
    (S : CompleteFiniteCharacterSystem (G := G) (X := X))
    (f : G → ℂ) (w : X → ℝ) (C : ℝ)
    (hw : ∀ χ, 0 ≤ w χ ∧ w χ ≤ C) :
    weightedPacketEnergy S f w ≤
      C * (∑ u : G, ‖f u‖ ^ 2) / (Fintype.card G : ℝ) := by
  classical
  unfold weightedPacketEnergy
  calc
    _ ≤ ∑ χ : X, C * ‖completePacketCoefficient S f χ‖ ^ 2 := by
      refine Finset.sum_le_sum fun χ hχ => ?_
      exact mul_le_mul_of_nonneg_right (hw χ).2 (sq_nonneg _)
    _ = C * ∑ χ : X, ‖completePacketCoefficient S f χ‖ ^ 2 := by
      rw [Finset.mul_sum]
    _ = C * ((∑ u : G, ‖f u‖ ^ 2) / (Fintype.card G : ℝ)) := by
      rw [completePacket_parseval]

end Erdos687Jacobs.Spine.PAP687
