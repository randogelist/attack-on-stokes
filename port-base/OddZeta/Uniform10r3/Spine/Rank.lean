import OddZeta.Uniform10r3.Spine.Hankel

/-! Selection of the very same monomial minor for the two estimates.
This only uses a rank inequality, not any special shape of pivot sets. -/
noncomputable section
namespace UniformOddZeta

theorem independent_restriction {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hk : k ≤ A.rank) :
    ∃ I : Fin k ↪ Fin m, LinearIndependent ℝ (fun i => A.row (I i)) := by
  classical
  rw [A.rank_eq_finrank_span_row] at hk
  obtain ⟨f, hf, _, hi⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range A.row)
  have pick : ∀ i : Fin k, ∃ j : Fin m, A.row j = f (Fin.castLE hk i) :=
    fun i => hf (Fin.castLE hk i)
  choose g hg using pick
  have inj : Function.Injective (Fin.castLE hk) := by
    intro i j h
    have hv := congrArg Fin.val h
    exact Fin.ext hv
  have hli : LinearIndependent ℝ (fun i => A.row (g i)) := by
    rw [show (fun i => A.row (g i)) = f ∘ Fin.castLE hk from funext hg]
    exact hi.comp _ inj
  have gi : Function.Injective g := by
    intro i j h
    apply hli.injective
    exact congrArg A.row h
  exact ⟨⟨g, gi⟩, hli⟩

theorem exists_nonzero_minor {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hk : k ≤ A.rank) :
    ∃ (I : Fin k ↪ Fin m) (J : Fin k ↪ Fin n),
      (A.submatrix I J).det ≠ 0 := by
  obtain ⟨I, hi⟩ := independent_restriction A hk
  let B : Matrix (Fin k) (Fin n) ℝ := A.submatrix I id
  have hb : LinearIndependent ℝ B.row := hi
  have hr : k ≤ B.transpose.rank := by
    rw [Matrix.rank_transpose, hb.rank_matrix, Fintype.card_fin]
  obtain ⟨J, hj⟩ := independent_restriction B.transpose hr
  have hc : LinearIndependent ℝ (A.submatrix I J).col := hj
  have hu : IsUnit (A.submatrix I J) := Matrix.linearIndependent_cols_iff_isUnit.mp hc
  exact ⟨I, J, ((A.submatrix I J).isUnit_iff_isUnit_det.mp hu).ne_zero⟩

def hankel (r t : ℕ) :
    Matrix (Fin (halfDegree r t + 1)) (Fin (halfDegree r t + 1)) ℝ :=
  Matrix.of fun i j => moment r t (i.val + j.val)

theorem pick_of_rank (r t : ℕ) (h : size r t ≤ (hankel r t).rank) :
    ∃ I J : Pick r t, delta r t I J ≠ 0 := by
  obtain ⟨I, J, hd⟩ := exists_nonzero_minor (hankel r t) h
  exact ⟨I, J, hd⟩

end UniformOddZeta
