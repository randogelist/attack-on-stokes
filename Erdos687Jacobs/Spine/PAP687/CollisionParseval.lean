import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
PAP-687 prelean: native character Parseval without an injectivity
assumption. Residue collisions remain as an explicit off-diagonal
Gram relation rather than being discarded.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Erdos687Jacobs.Spine.PAP687

/-- Finite packet over a possibly colliding residue map. -/
def collisionPacket {I : Type*} (q : ℕ) (S : Finset I)
    (e : I → ZMod q) (u : I → ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ i ∈ S, u i * χ (e i)

/-- The native character Gram detects equality of residue classes,
not equality of source indices. -/
theorem nativeCharacterGram_collision
    {I : Type*} (q : ℕ) [NeZero q]
    (S : Finset I) (e : I → ZMod q)
    (hunit : ∀ i ∈ S, IsUnit (e i))
    (i j : I) (hi : i ∈ S) :
    (∑ χ : DirichletCharacter ℂ q,
      star (χ (e i)) * χ (e j)) =
      if e i = e j then (q.totient : ℂ) else 0 := by
  rw [MulChar.star_apply' (χ) (e i), MulChar.inv_apply_eq_inv']
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hunit i hi)]
  simp

/-- Exact collision-aware complex Parseval: every pair of source
indices with the same residue contributes to the Gram. -/
theorem collisionPacket_parseval_complex
    {I : Type*} (q : ℕ) [NeZero q]
    (S : Finset I) (e : I → ZMod q) (u : I → ℂ)
    (hunit : ∀ i ∈ S, IsUnit (e i)) :
    (∑ χ : DirichletCharacter ℂ q,
      star (collisionPacket q S e u χ) *
        collisionPacket q S e u χ) =
      (q.totient : ℂ) *
        ∑ i ∈ S, ∑ j ∈ S,
          if e i = e j then star (u i) * u j else 0 := by
  classical
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ i ∈ S, ∑ j ∈ S,
        (star (u i) * u j) * (star (χ (e i)) * χ (e j)) := by
      apply Finset.sum_congr rfl
      intro χ _
      unfold collisionPacket
      have hs : star (∑ i ∈ S, u i * χ (e i)) =
          ∑ i ∈ S, star (u i * χ (e i)) :=
        map_sum (starRingEnd ℂ) _ _
      rw [hs, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [star_mul]
      ring
    _ = ∑ i ∈ S, ∑ j ∈ S, (star (u i) * u j) *
        (∑ χ : DirichletCharacter ℂ q, star (χ (e i)) * χ (e j)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
    _ = (q.totient : ℂ) *
        ∑ i ∈ S, ∑ j ∈ S,
          if e i = e j then star (u i) * u j else 0 := by
      rw [nativeCharacterGram_collision q S e hunit]
      simp_rw [mul_ite, mul_zero, mul_comm (q.totient : ℂ)]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : e i = e j <;> simp [h, mul_comm, mul_left_comm, mul_assoc]

end Erdos687Jacobs.Spine.PAP687
