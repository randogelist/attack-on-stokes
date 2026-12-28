import Mathlib

/-!
# Rational translation of coordinate monomials

A word lists the matrix entries in a product, allowing repetitions. Left
multiplication by a rational matrix acts on the words of each fixed length
by rational coefficients. Orthogonality is unnecessary for this identity.
-/

namespace SO3Transfer

set_option autoImplicit false

noncomputable section

abbrev Axis := Fin 3
abbrev Slot := Axis × Axis
abbrev Word (d : ℕ) := Fin d → Slot

def monomial {d : ℕ} (a : Word d) (R : Axis → Axis → ℂ) : ℂ :=
  ∏ n, R (a n).1 (a n).2

theorem monomial_zero (a : Word 0) (R : Axis → Axis → ℂ) :
    monomial a R = 1 := by
  exact Fin.prod_univ_zero (fun n => R (a n).1 (a n).2)

theorem monomial_one (i j : Axis) (R : Axis → Axis → ℂ) :
    monomial (d := 1) (fun _ => (i, j)) R = R i j := by
  exact Fin.prod_univ_one (fun _ => R i j)

theorem monomial_append {d e : ℕ} (a : Word d) (b : Word e)
    (R : Axis → Axis → ℂ) :
    monomial (Fin.append a b) R = monomial a R * monomial b R := by
  unfold monomial
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private def entryCoeff (γ : Axis → Axis → ℚ) (s t : Slot) : ℚ :=
  if t.2 = s.2 then γ s.1 t.1 else 0

private theorem translate_coordinate (γ : Axis → Axis → ℚ) (s : Slot)
    (R : Axis → Axis → ℂ) :
    (∑ k, (γ s.1 k : ℂ) * R k s.2) =
      ∑ t : Slot, (entryCoeff γ s t : ℂ) * R t.1 t.2 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  symm
  rw [Finset.sum_eq_single s.2]
  · simp [entryCoeff]
  · intro j _ hj
    simp [entryCoeff, hj]
  · simp

theorem translate_monomial {d : ℕ} (γ : Axis → Axis → ℚ) (a : Word d) :
    ∃ c : Word d → ℚ, ∀ R : Axis → Axis → ℂ,
      monomial a (fun i j => ∑ k, (γ i k : ℂ) * R k j) =
        ∑ b : Word d, (c b : ℂ) * monomial b R := by
  refine ⟨fun b => ∏ n, entryCoeff γ (a n) (b n), ?_⟩
  intro R
  calc
    _ = ∏ n, ∑ t : Slot, (entryCoeff γ (a n) t : ℂ) * R t.1 t.2 := by
      unfold monomial
      apply Finset.prod_congr rfl
      intro n _
      exact translate_coordinate γ (a n) R
    _ = ∑ b : Word d, ∏ n, (entryCoeff γ (a n) (b n) : ℂ) * R (b n).1 (b n).2 :=
      Fintype.prod_sum (κ := fun _ : Fin d => Slot)
        (fun n t => (entryCoeff γ (a n) t : ℂ) * R t.1 t.2)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.prod_mul_distrib]
      have castProd : ((∏ n, entryCoeff γ (a n) (b n) : ℚ) : ℂ) =
          ∏ n, (entryCoeff γ (a n) (b n) : ℂ) :=
        map_prod (Rat.castHom ℂ) (fun n => entryCoeff γ (a n) (b n)) Finset.univ
      exact congrArg (fun z : ℂ => z * monomial b R) castProd.symm

end

end SO3Transfer
