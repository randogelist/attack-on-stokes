import Mathlib

/-! A bilinear comparison yields nonsingular samples on both sides.
Cramer's rule supplies the testing vectors for one column at a time. -/

noncomputable section
namespace UniformOddZeta.Sampling
open Matrix

def columns {k : ℕ} {Ω : Type*} (x : Ω → Fin k → ℂ) (u : Fin k → Ω) :
    Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => x (u j) i

def Dominated {k : ℕ} {Ω : Type*} (A : Matrix (Fin k) (Fin k) ℂ)
    (x y : Ω → Fin k → ℂ) (B : ℝ) : Prop :=
  ∀ c d : Fin k → ℂ, ∃ u v : Ω,
    ‖c ⬝ᵥ (A *ᵥ d)‖ ≤ B * ‖c ⬝ᵥ x u‖ * ‖d ⬝ᵥ y v‖

variable {k : ℕ} {Ω : Type*} {A : Matrix (Fin k) (Fin k) ℂ}
    {x y : Ω → Fin k → ℂ} {B : ℝ}

theorem Dominated.transpose (h : Dominated A x y B) :
    Dominated A.transpose y x B := by
  intro c d
  obtain ⟨u, v, huv⟩ := h d c
  refine ⟨v, u, ?_⟩
  rw [Matrix.dotProduct_transpose_mulVec, mul_right_comm B]
  exact huv

theorem adjugate_dot_column (N : Matrix (Fin k) (Fin k) ℂ) (j : Fin k)
    (w : Fin k → ℂ) :
    N.adjugate j ⬝ᵥ w = (N.updateCol j w).det := by
  change (N.adjugate *ᵥ w) j = _
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]

theorem Dominated.replace_column (h : Dominated A x y B) (hA : A.det ≠ 0)
    (N : Matrix (Fin k) (Fin k) ℂ) (hN : N.det ≠ 0) (j : Fin k) :
    ∃ u : Ω, (N.updateCol j (x u)).det ≠ 0 := by
  obtain ⟨u, v, huv⟩ := h (N.adjugate j) (A.cramer (fun i => N i j))
  rw [Matrix.mulVec_cramer, dotProduct_smul, smul_eq_mul, adjugate_dot_column,
    Matrix.updateCol_eq_self, adjugate_dot_column] at huv
  refine ⟨u, ?_⟩
  intro hz
  rw [hz, norm_zero, mul_zero, zero_mul] at huv
  exact (not_le_of_gt (norm_pos_iff.mpr (mul_ne_zero hA hN))) huv

theorem Dominated.left_columns (h : Dominated A x y B) (hA : A.det ≠ 0) :
    ∃ u : Fin k → Ω, (columns x u).det ≠ 0 := by
  classical
  have step : ∀ s : Finset (Fin k), ∃ N : Matrix (Fin k) (Fin k) ℂ,
      N.det ≠ 0 ∧ ∀ j ∈ s, ∃ u : Ω, ∀ i, N i j = x u i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨A, hA, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨N, hN, hp⟩ := ih
      obtain ⟨u, hu⟩ := h.replace_column hA N hN j
      refine ⟨N.updateCol j (x u), hu, ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ⟨u, fun i => Matrix.updateCol_self⟩
      · have hbj : b ≠ j := by
          intro he
          exact hj (he ▸ hb)
        obtain ⟨v, hv⟩ := hp b hb
        refine ⟨v, fun i => ?_⟩
        rw [Matrix.updateCol_ne hbj, hv i]
  obtain ⟨N, hN, hp⟩ := step Finset.univ
  have hall : ∀ j : Fin k, ∃ u : Ω, ∀ i, N i j = x u i :=
    fun j => hp j (Finset.mem_univ _)
  choose u hu using hall
  have he : N = columns x u := Matrix.ext fun i j => hu j i
  exact ⟨u, he ▸ hN⟩

theorem Dominated.right_columns (h : Dominated A x y B) (hA : A.det ≠ 0) :
    ∃ v : Fin k → Ω, (columns y v).det ≠ 0 :=
  h.transpose.left_columns (by rw [Matrix.det_transpose]; exact hA)

end UniformOddZeta.Sampling
