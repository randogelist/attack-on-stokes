import Mathlib

/-!
PAP-687 downstream prelean: finite character-packet Fourier inversion.

The character orthogonality relation is an explicit structure field.
The module proves only the finite algebraic inversion formula; it
does not assert that a particular Lean Dirichlet-character family
satisfies this structure without supplying the corresponding native
orthogonality theorem.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {G X : Type*}
variable [Fintype G] [Fintype X] [DecidableEq G]

/-- A finite orthogonal character system on a finite parameter set. -/
structure FiniteCharacterSystem where
  eval : X → G → ℂ
  orthogonality : ∀ u v : G,
    (∑ χ : X, eval χ u * star (eval χ v)) =
      if u = v then (Fintype.card G : ℂ) else 0

/-- Fourier coefficient of a function at a finite character. -/
def packetCoefficient
    (S : FiniteCharacterSystem (G := G) (X := X))
    (f : G → ℂ) (χ : X) : ℂ :=
  (∑ u : G, f u * star (S.eval χ u)) / (Fintype.card G : ℂ)

/-- Exact finite character inversion under the stated orthogonality law. -/
theorem packet_fourier_inversion
    (S : FiniteCharacterSystem (G := G) (X := X))
    (f : G → ℂ) (g : G) :
    (∑ χ : X, packetCoefficient S f χ * S.eval χ g) = f g := by
  classical
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨g⟩).ne'
  unfold packetCoefficient
  rw [← Finset.sum_div]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_div]
  congr 1
  calc
    (∑ u : G, f u *
        (∑ χ : X, star (S.eval χ u) * S.eval χ g)) =
      ∑ u : G, f u *
        (∑ χ : X, S.eval χ g * star (S.eval χ u)) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          congr 2
          apply Finset.sum_congr rfl
          intro χ hχ
          ring
    _ = ∑ u : G, f u *
        (if u = g then (Fintype.card G : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [S.orthogonality]
    _ = f g * (Fintype.card G : ℂ) := by
          simp
          ring

end Erdos687Jacobs.Spine.PAP687
