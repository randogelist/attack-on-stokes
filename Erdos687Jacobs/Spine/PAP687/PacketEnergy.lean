import Spine.PAP687.CharacterPacket

/-!
PAP-687 downstream prelean: finite packet energy and weighted
coefficient interfaces.

The Parseval law is an explicit field, not proved by this module.
A later adapter must derive it from the pinned native
Dirichlet-character orthogonality theorem.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {G X : Type*}
variable [Fintype G] [Fintype X] [DecidableEq G] [DecidableEq X]

/-- Analysis coefficient in the finite Fourier normalization. -/
def packetEnergyCoefficient
    (eval : X → G → ℂ) (f : G → ℂ) (χ : X) : ℂ :=
  (∑ u : G, f u * star (eval χ u)) / (Fintype.card G : ℂ)

/-- Finite orthogonal character system together with its Parseval law.
The energy identity is kept as an explicit attachment obligation. -/
structure ParsevalFiniteCharacterSystem where
  eval : X → G → ℂ
  synthesisOrthogonality : ∀ u v : G,
    (∑ χ : X, star (eval χ u) * eval χ v) =
      if u = v then (Fintype.card G : ℂ) else 0
  parseval : ∀ f : G → ℂ,
    (∑ χ : X, ‖packetEnergyCoefficient eval f χ‖ ^ 2) =
      (∑ u : G, ‖f u‖ ^ 2) / (Fintype.card G : ℝ)

/-- Parseval receiver, exposed as a theorem for downstream modules. -/
theorem packetEnergy_parseval
    (S : ParsevalFiniteCharacterSystem (G := G) (X := X))
    (f : G → ℂ) :
    (∑ χ : X, ‖packetEnergyCoefficient S.eval f χ‖ ^ 2) =
      (∑ u : G, ‖f u‖ ^ 2) / (Fintype.card G : ℝ) :=
  S.parseval f

/-- Weighted packet energy: receiver for an external nonnegative
frequency weight. -/
def weightedPacketEnergy
    (S : ParsevalFiniteCharacterSystem (G := G) (X := X))
    (f : G → ℂ) (w : X → ℝ) : ℝ :=
  ∑ χ : X, w χ * ‖packetEnergyCoefficient S.eval f χ‖ ^ 2

/-- A uniform upper weight transfers Parseval to weighted energy. -/
theorem weightedPacketEnergy_le
    (S : ParsevalFiniteCharacterSystem (G := G) (X := X))
    (f : G → ℂ) (w : X → ℝ) (C : ℝ)
    (hw : ∀ χ, 0 ≤ w χ ∧ w χ ≤ C) :
    weightedPacketEnergy S f w ≤
      C * (∑ u : G, ‖f u‖ ^ 2) / (Fintype.card G : ℝ) := by
  classical
  unfold weightedPacketEnergy
  calc
    _ ≤ ∑ χ : X, C * ‖packetEnergyCoefficient S.eval f χ‖ ^ 2 := by
      refine Finset.sum_le_sum fun χ hχ => ?_
      exact mul_le_mul_of_nonneg_right (hw χ).2 (sq_nonneg _)
    _ = C * ∑ χ : X, ‖packetEnergyCoefficient S.eval f χ‖ ^ 2 := by
      rw [Finset.mul_sum]
    _ = C * ((∑ u : G, ‖f u‖ ^ 2) / (Fintype.card G : ℝ)) := by
      rw [packetEnergy_parseval]

end Erdos687Jacobs.Spine.PAP687
