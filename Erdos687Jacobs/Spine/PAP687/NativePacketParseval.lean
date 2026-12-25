import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
PAP-687 prelean: native Dirichlet-character packet Gram and Parseval.

This adapts the project's existing precompile-character-parseval
donor to the PAP spine. The hypotheses explicitly require distinct
unit residues; no completeness claim is made for a non-injective
residue list.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Erdos687Jacobs.Spine.PAP687

/-- Finite packet over a selected set of unit residues modulo q. -/
def nativePacket {I : Type*} (q : ℕ) (S : Finset I)
    (e : I → ZMod q) (u : I → ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ i ∈ S, u i * χ (e i)

/-- Native character Gram on distinct unit residues. -/
theorem nativeCharacterGram
    {I : Type*} [DecidableEq I] (q : ℕ) [NeZero q]
    (S : Finset I) (e : I → ZMod q)
    (hunit : ∀ i ∈ S, IsUnit (e i))
    (hinj : ∀ i ∈ S, ∀ j ∈ S, e i = e j → i = j)
    (i j : I) (hi : i ∈ S) (hj : j ∈ S) :
    (∑ χ : DirichletCharacter ℂ q,
      star (χ (e i)) * χ (e j)) =
      if i = j then (q.totient : ℂ) else 0 := by
  rw [MulChar.star_apply' (χ) (e i), MulChar.inv_apply_eq_inv']
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hunit i hi)]
  by_cases h : i = j
  · subst j
    simp
  · have he : e i ≠ e j := fun heq => h (hinj i hi j hj heq)
    simp [h, he]

/-- Exact complex Parseval for the finite character packet. -/
theorem nativePacket_parseval_complex
    {I : Type*} [DecidableEq I] (q : ℕ) [NeZero q]
    (S : Finset I) (e : I → ZMod q) (u : I → ℂ)
    (hunit : ∀ i ∈ S, IsUnit (e i))
    (hinj : ∀ i ∈ S, ∀ j ∈ S, e i = e j → i = j) :
    (∑ χ : DirichletCharacter ℂ q,
      star (nativePacket q S e u χ) * nativePacket q S e u χ) =
      (q.totient : ℂ) * ∑ i ∈ S, star (u i) * u i := by
  classical
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ i ∈ S, ∑ j ∈ S,
        (star (u i) * u j) * (star (χ (e i)) * χ (e j)) := by
      apply Finset.sum_congr rfl
      intro χ _
      unfold nativePacket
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
    _ = (q.totient : ℂ) * ∑ i ∈ S, star (u i) * u i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · rw [nativeCharacterGram q S e hunit hinj i i hi hi, if_pos rfl]
        ring
      · intro j hj hji
        rw [nativeCharacterGram q S e hunit hinj i j hi hj,
          if_neg (Ne.symm hji), mul_zero]
      · intro h
        exact (h hi).elim

/-- Real-norm form of the native finite character Parseval identity. -/
theorem nativePacket_parseval
    {I : Type*} [DecidableEq I] (q : ℕ) [NeZero q]
    (S : Finset I) (e : I → ZMod q) (u : I → ℂ)
    (hunit : ∀ i ∈ S, IsUnit (e i))
    (hinj : ∀ i ∈ S, ∀ j ∈ S, e i = e j → i = j) :
    (∑ χ : DirichletCharacter ℂ q, ‖nativePacket q S e u χ‖ ^ 2) =
      (q.totient : ℝ) * ∑ i ∈ S, ‖u i‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.star_def, Complex.conj_mul'] using
    nativePacket_parseval_complex q S e u hunit hinj

end Erdos687Jacobs.Spine.PAP687
