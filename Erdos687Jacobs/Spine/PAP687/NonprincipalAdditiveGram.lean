import Mathlib

/-!
PAP-687 prelean: remove the principal additive frequency from
the complete finite additive-character Gram.

The complete orthogonality identity is explicit attachment data.
Removing the zero frequency gives exactly qI-J on the residue
space, with the normalization stated rather than inferred.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {R H : Type*}
variable [Fintype R] [Fintype H] [DecidableEq H]

/-- Complete additive-character orthogonality, with q=|R|. -/
structure CompleteAdditiveOrthogonality where
  eval : H → R → ℂ
  complete : ∀ x y : R,
    (∑ h : H, star (eval h x) * eval h y) =
      if x = y then (Fintype.card R : ℂ) else 0
  principal : H

/-- Gram after deleting the distinguished principal frequency. -/
def nonprincipalAdditiveGram
    (A : CompleteAdditiveOrthogonality (R := R) (H := H))
    (x y : R) : ℂ :=
  ∑ h ∈ Finset.univ.erase A.principal,
    star (A.eval h x) * A.eval h y

/-- The nonprincipal Gram is the complete Gram minus its
principal rank-one contribution. -/
theorem nonprincipalAdditiveGram_eq
    (A : CompleteAdditiveOrthogonality (R := R) (H := H))
    (x y : R) :
    nonprincipalAdditiveGram A x y =
      (if x = y then (Fintype.card R : ℂ) else 0) -
        star (A.eval A.principal x) * A.eval A.principal y := by
  classical
  unfold nonprincipalAdditiveGram
  rw [← Finset.add_sum_erase Finset.univ
    (Finset.mem_univ A.principal)]
  rw [A.complete]
  simp [Finset.sum_add_distrib]

/-- If the principal additive character is constant one, the
nonprincipal Gram is exactly qI-J. -/
theorem nonprincipalAdditiveGram_qIminusJ
    (A : CompleteAdditiveOrthogonality (R := R) (H := H))
    (hone : ∀ x, A.eval A.principal x = 1)
    (x y : R) :
    nonprincipalAdditiveGram A x y =
      (if x = y then (Fintype.card R : ℂ) else 0) - 1 := by
  rw [nonprincipalAdditiveGram_eq]
  simp [hone]

end Erdos687Jacobs.Spine.PAP687
