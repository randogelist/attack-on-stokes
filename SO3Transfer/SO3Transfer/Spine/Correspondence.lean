import SO3Transfer.Spine.Arithmetic
import SO3Transfer.Spine.Moments
import SO3Transfer.Spine.Normalization

/-! A sum of p+1 translations by rational rotations, on finitely many copies
of the compact real group. The functions are fixed. Every individual
translation and choice of component may vary with the prime and the row. -/
namespace SO3Transfer
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups

variable {J : Type*}

def RotationSum (F : J → C(Rot, ℂ)) (p : ℕ) (l : ℂ) : Prop :=
  ∀ j, ∃ (dest : Fin (p+1) → J) (u : Fin (p+1) → RationalRotation),
    ∑ k, shift (u k).g⁻¹ (F (dest k)) = l • F j

def vector (F : J → C(Rot, ℂ)) (d : ℕ) (i : J × Word d) : ℂ :=
  moment (F i.1) i.2

theorem vector_nonzero (F : J → C(Rot, ℂ)) (h : ∃ j x, F j x ≠ 0) :
    ∃ d : ℕ, ∃ i : J × Word d, vector F d i ≠ 0 := by
  obtain ⟨j, x, hx⟩ := h
  obtain ⟨d, a, ha⟩ := detecting_word (F j) x hx
  exact ⟨d, (j, a), ha⟩

variable [Fintype J]

/-- Insert the translated word coefficients in the selected component. -/
private theorem translated_row (F : J → C(Rot, ℂ)) (j : J) (u : RationalRotation)
    {d : ℕ} (a : Word d) :
    ∃ row : J × Word d → ℚ,
      ∑ i, (row i : ℂ) * vector F d i = moment (shift u.g⁻¹ (F j)) a := by
  classical
  obtain ⟨c, hc⟩ := shifted_moment u a
  refine ⟨fun i => if i.1 = j then c i.2 else 0, ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j, hc (F j)]
  · simp [vector]
  · intro j' _ hne
    simp [hne]
  · simp

theorem RotationSum.matrix {F : J → C(Rot, ℂ)} {p : ℕ} {l : ℂ}
    (h : RotationSum F p l) (d : ℕ) :
    ∃ B : (J × Word d) → (J × Word d) → ℚ,
      ∀ i, ∑ j, (B i j : ℂ) * vector F d j = l * vector F d i := by
  classical
  suffices rows : ∀ i : J × Word d, ∃ row : J × Word d → ℚ,
      ∑ j, (row j : ℂ) * vector F d j = l * vector F d i by
    choose B hB using rows
    exact ⟨B, hB⟩
  rintro ⟨i, a⟩
  obtain ⟨dest, u, he⟩ := h i
  choose r hr using fun k => translated_row F (dest k) (u k) a
  refine ⟨fun j => ∑ k, r k j, ?_⟩
  calc
    _ = ∑ j : J × Word d, ∑ k : Fin (p+1), (r k j : ℂ) * vector F d j := by
      simp only [Rat.cast_sum, Finset.sum_mul]
    _ = ∑ k : Fin (p+1), moment (shift (u k).g⁻¹ (F (dest k))) a := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hr k
    _ = moment (∑ k, shift (u k).g⁻¹ (F (dest k))) a := by
      unfold moment
      rw [Finset.sum_mul, map_sum]
    _ = l * vector F d (i, a) := by
      rw [he]
      change haarAverage ((l • F i) * wordMap a) = l * haarAverage (F i * wordMap a)
      rw [smul_mul_assoc, map_smul, smul_eq_mul]

/-- Either central conjugacy class would force a square root of the prime
to act on the same nonzero rational space of moments. -/
theorem finite_central_sums (F : J → C(Rot, ℂ)) (h : ∃ j x, F j x ≠ 0) :
    {p : ℕ | p.Prime ∧ ∃ s : SL(2, ℂ), (s = 1 ∨ s = -1) ∧
      RotationSum F p (satakeValue p s)}.Finite := by
  obtain ⟨d, hv⟩ := vector_nonzero F h
  apply (SO3Hecke.finite_half (vector F d) hv).subset
  rintro p ⟨hp, s, hs, he⟩
  obtain ⟨B, hB⟩ := he.matrix d
  exact ⟨hp, B, satakeValue p s, central_square p s hs, hB⟩

end
end SO3Transfer
