import Mathlib

/-!
# WX05 pointwise tail-moment selection [UNCOMPILED]

This file isolates the finite-dimensional part of WX05. It does not assume
prime covariance-measure independence and does not prove fixed-block
uniformization. Its input is exactly the pointwise tail-spanning statement;
its output is a finite block of distinct late exponents whose moment vectors
are linearly independent.

The measure-theoretic proof that covariance-measure independence implies
TailMomentSpans is specified in PROOF_DESIGN.md and remains to be formalized.
-/

set_option autoImplicit false

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation1.WX05

/-- Every tail of the moment-vector sequence spans the full coordinate space. -/
def TailMomentSpans {d : ℕ} (moment : ℕ → Fin d → ℝ) : Prop :=
  ∀ n : ℕ,
    Submodule.span ℝ
      (Set.range (fun j : {k : ℕ // n ≤ k} => moment j.1)) = ⊤

/--
A tail-spanning sequence in a finite-dimensional coordinate space contains
a basis indexed by Fin d. The resulting indices are distinct and all lie
in the requested tail.

This is the finite-dimensional selection step only. When the moment
sequence is formed from a full code, the selected block may depend on that
full code, including the digits at the selected indices. This theorem does
not establish the fixed-block RankBlock quantifier.
-/
theorem exists_injective_tail_moment_block
    {d : ℕ} (moment : ℕ → Fin d → ℝ)
    (hspan : TailMomentSpans moment) :
    ∀ n : ℕ,
      ∃ J : Fin d → ℕ,
        Function.Injective J ∧
        (∀ i, n ≤ J i) ∧
        LinearIndependent ℝ (fun i => moment (J i)) := by
  intro n
  let I : Type := {j : ℕ // n ≤ j}
  let f : I → (Fin d → ℝ) := fun j => moment j.1
  obtain ⟨κ, a, ha, hspan', hli⟩ := exists_linearIndependent' ℝ f
  have htop : Submodule.span ℝ (Set.range (f ∘ a)) = ⊤ := by
    rw [hspan']
    exact hspan n
  have hfinite : Finite κ :=
    Cardinal.mk_lt_aleph0_iff.mp hli.lt_aleph0_of_finiteDimensional
  letI : Fintype κ := Fintype.ofFinite κ
  let B : Basis κ ℝ (Fin d → ℝ) := Basis.mk hli htop.ge
  have hcard : Fintype.card κ = d := by
    have hB : finrank ℝ (Fin d → ℝ) = Fintype.card κ :=
      finrank_eq_card_basis B
    have hdim : finrank ℝ (Fin d → ℝ) = d := by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  let e : Fin d ≃ κ :=
    (Equiv.cast hcard.symm).trans (Fintype.equivFin κ).symm
  let J : Fin d → ℕ := fun i => (a (e i)).1
  refine ⟨J, ?_, ?_, ?_⟩
  · intro i j hij
    apply e.injective
    apply ha
    exact Subtype.val_injective hij
  · intro i
    exact (a (e i)).2
  · have hli' : LinearIndependent ℝ (fun i : Fin d => f (a (e i))) :=
      hli.comp e e.injective
    simpa [J, f] using hli'

/--
If the columns of a square real matrix are linearly independent, its
determinant is nonzero. This is the matrix bridge needed to turn the
selected moment-vector basis into the WX05 covariance determinant.
-/
theorem det_ne_zero_of_column_linearIndependent
    {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hli : LinearIndependent ℝ (fun j : Fin d => fun i : Fin d => M i j)) :
    M.det ≠ 0 := by
  have hrows : LinearIndependent ℝ (Matrix.transpose M).row := by
    simpa only [Matrix.row_transpose] using hli
  have hinj : Function.Injective (Matrix.transpose M).vecMul :=
    Matrix.vecMul_injective_iff.mpr hrows
  have hnoKernel :
      ¬ ∃ v : Fin d → ℝ, v ≠ 0 ∧ v ᵥ* Matrix.transpose M = 0 := by
    rintro ⟨v, hv, hv0⟩
    have hz : (Matrix.transpose M).vecMul v =
        (Matrix.transpose M).vecMul 0 := by
      simpa using hv0
    exact hv (hinj hz)
  have hdet : (Matrix.transpose M).det ≠ 0 := by
    intro hz
    obtain ⟨v, hv, hv0⟩ :=
      Matrix.exists_vecMul_eq_zero_iff.mpr hz
    exact hnoKernel ⟨v, hv, hv0⟩
  simpa [Matrix.det_transpose] using hdet

/--
Combined pointwise selection: every tail-spanning moment sequence has a
late block whose covariance-style moment matrix has nonzero determinant.
The selected block remains dependent on the input moment sequence.
-/
theorem exists_injective_tail_moment_block_det
    {d : ℕ} (moment : ℕ → Fin d → ℝ)
    (hspan : TailMomentSpans moment) :
    ∀ n : ℕ,
      ∃ J : Fin d → ℕ,
        Function.Injective J ∧
        (∀ i, n ≤ J i) ∧
        (Matrix.det (fun i j => moment (J j) i) ≠ 0) := by
  intro n
  obtain ⟨J, hJ, hlate, hli⟩ :=
    exists_injective_tail_moment_block moment hspan n
  refine ⟨J, hJ, hlate, ?_⟩
  exact det_ne_zero_of_column_linearIndependent
    (fun i j => moment (J j) i) hli

end NumberTheory.FrontdoorSpecialisation1.WX05
