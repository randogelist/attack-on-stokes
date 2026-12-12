import KTheta6N.Spine.P5Small

/-!
Candidate degree bounds for the actual concrete small-prime entry.
These declarations have not been compiled or axiom-audited.  They discharge
the polynomial-degree side condition only.  No polynomial-value or residue
p-adic estimate is asserted.
-/

open Polynomial

namespace KTheta.Phase6Small

noncomputable section

/-- The concrete numerator has degree at most the degree of its three
explicit polynomial factors. -/
theorem entryNumerator_natDegree_le (n : ℕ) (i j : Fin (6*n)) :
    (Phase5Small.entryNumerator n i j).natDegree ≤ 5*n + i.val + j.val := by
  have hD : (Family.D n ^ 5).natDegree = 5*n := by
    simp only [natDegree_pow, NormMiddle.D_eq, Apery.natDegree_D]
  have hmul₁ : (Family.D n ^ 5 * Phase3Small.monicRow i.val).natDegree ≤
      (Family.D n ^ 5).natDegree + (Phase3Small.monicRow i.val).natDegree :=
    Polynomial.natDegree_mul_le
  have hmul₂ : (Family.D n ^ 5 * Phase3Small.monicRow i.val *
      Phase3Small.monicRow j.val).natDegree ≤
      (Family.D n ^ 5 * Phase3Small.monicRow i.val).natDegree +
        (Phase3Small.monicRow j.val).natDegree :=
    Polynomial.natDegree_mul_le
  have hconst := Polynomial.natDegree_C_mul_le
    (Phase3Small.entryScale n * Phase3Small.rowCoefficient i.val *
      Phase3Small.rowCoefficient j.val)
    (Family.D n ^ 5 * Phase3Small.monicRow i.val * Phase3Small.monicRow j.val)
  rw [hD, Phase3Small.monicRow_natDegree] at hmul₁
  rw [Phase3Small.monicRow_natDegree] at hmul₂
  unfold Phase5Small.entryNumerator
  omega

/-- Pullback by the negative square doubles degree, while its prefactor
adds at most five. -/
theorem pull_natDegree_le (K : ℕ) (P : ℚ[X]) :
    (Apery.pull K P).natDegree ≤ 5 + 2*P.natDegree := by
  have hcomp : (P.comp (-X^2)).natDegree ≤ 2*P.natDegree := by
    calc
      _ ≤ P.natDegree * (-X^2 : ℚ[X]).natDegree := Polynomial.natDegree_comp_le
      _ = 2*P.natDegree := by
        rw [natDegree_neg, natDegree_X_pow]
        omega
  have hfront : (C ((-1 : ℚ)^K) * X^5).natDegree ≤ 5 := by
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  unfold Apery.pull
  calc
    _ ≤ (C ((-1 : ℚ)^K) * X^5).natDegree +
        (P.comp (-X^2)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 5 + 2*P.natDegree := Nat.add_le_add hfront hcomp

/-- The degree premise in the audited small-entry pullback theorem is
automatic for every actual matrix entry, including the empty-index case. -/
theorem concrete_polyPart_natDegree_le (n : ℕ) (i j : Fin (6*n)) :
    (Apery.polyPart (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
      (Apery.PlK (8*n))).natDegree ≤ 34*n+1 := by
  have hpoly := Apery.natDegree_polyPart_le
    (Apery.pull (8*n) (Phase5Small.entryNumerator n i j)) (Apery.PlK (8*n))
  have hpull := pull_natDegree_le (8*n) (Phase5Small.entryNumerator n i j)
  have hentry := entryNumerator_natDegree_le n i j
  have hi := i.isLt
  have hj := j.isLt
  omega

/-- Any signed pole at which the actual numerator factor `D n` vanishes
has zero residue. This remains true even at an exceptional prime. -/
theorem residue_zero_of_D_root (n : ℕ) (i j : Fin (6*n)) (r : ℤ)
    (hr : r ∈ Apery.PlK (8*n))
    (hroot : (Family.D n).eval (-(r : ℚ)^2) = 0) :
    Apery.resP (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
      (Apery.PlK (8*n)) r = 0 := by
  rw [Phase2Small.signed_pole_residue n _ r hr]
  simp [Phase5Small.entryNumerator, hroot]

/-- The positive pullback poles with indices at most n have zero residue. -/
theorem residue_zero_positive_small (n : ℕ) (i j : Fin (6*n)) (a : ℕ)
    (ha : 1 ≤ a) (han : a ≤ n) :
    Apery.resP (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
      (Apery.PlK (8*n)) (a : ℤ) = 0 := by
  have ha8 : a ∈ Finset.Icc 1 (8*n) := Finset.mem_Icc.mpr ⟨ha, by omega⟩
  have hr : (a : ℤ) ∈ Apery.PlK (8*n) := by
    unfold Apery.PlK
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha8)
  have hD : (Family.D n).eval (-(a : ℚ)^2) = 0 := by
    rw [NormMiddle.D_eq]
    exact Apery.eval_D_eq_zero (Finset.mem_Icc.mpr ⟨ha, han⟩)
  apply residue_zero_of_D_root n i j (a : ℤ) hr
  simpa only [Int.cast_natCast] using hD

/-- The corresponding negative pullback poles also have zero residue. -/
theorem residue_zero_negative_small (n : ℕ) (i j : Fin (6*n)) (a : ℕ)
    (ha : 1 ≤ a) (han : a ≤ n) :
    Apery.resP (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
      (Apery.PlK (8*n)) (-(a : ℤ)) = 0 := by
  have ha8 : a ∈ Finset.Icc 1 (8*n) := Finset.mem_Icc.mpr ⟨ha, by omega⟩
  have hr : (-(a : ℤ)) ∈ Apery.PlK (8*n) := by
    unfold Apery.PlK
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha8)
  have hD : (Family.D n).eval (-(a : ℚ)^2) = 0 := by
    rw [NormMiddle.D_eq]
    exact Apery.eval_D_eq_zero (Finset.mem_Icc.mpr ⟨ha, han⟩)
  apply residue_zero_of_D_root n i j (-(a : ℤ)) hr
  simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hD

/-- The exact remaining p-adic requirements are just the polynomial-part
values and pole residues: their common degree budget is now supplied by the
concrete construction. -/
theorem concrete_entry_of_values_and_residues (n p : ℕ) [Fact p.Prime]
    (i j : Fin (6*n))
    (hvalues : ∀ m ≤ 34*n+1,
      Apery.VG p ((Apery.polyPart (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
        (Apery.PlK (8*n))).eval (m : ℚ))
          (-(2 * (Nat.log p (34*n+2) : ℚ))))
    (hresidue : ∀ r ∈ Apery.PlK (8*n),
      Apery.VG p (Apery.resP (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
        (Apery.PlK (8*n)) r) (-(Nat.log p (34*n+2) : ℚ))) :
    Apery.GV p (Phase3Small.concreteMatrix n i j) (CustomSmallEntry.entryDepth n p) :=
  Phase5Small.concreteMatrix_entry_of_pullback_parts n p i j
    (concrete_polyPart_natDegree_le n i j) hvalues hresidue

end
end KTheta.Phase6Small
