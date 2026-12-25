import Spine.PAP687.SparseAdjointOperator

/-!
PAP-687 prelean: exact sparse-adjoint Gram expansion.

The adjoint norm is expanded into a double prime-index Gram.
This is the finite algebraic form of D180 (R2); estimates for
the off-diagonal Ramanujan entries remain the analytic WX.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {P B S : Type*}
variable [Fintype P] [Fintype B] [Fintype S]

/-- Complex squared norm written as conjugate times value. -/
def complexEnergy (V : S → ℂ) : ℂ :=
  ∑ n : S, star (V n) * V n

/-- Prime-pair Gram entry of the selected incidence columns. -/
def selectedColumnGram
    (A : S → P → B → ℂ) (b : P → B) (p p' : P) : ℂ :=
  ∑ n : S, star (A n p (b p)) * A n p' (b p')

/-- Signed prime-pair quadratic form corresponding to the sparse selector. -/
def sparseAdjointGram
    (A : S → P → B → ℂ) (b : P → B) (eps : P → ℂ) : ℂ :=
  ∑ p : P, ∑ p' : P,
    star (eps p) * eps p' * selectedColumnGram A b p p'

/-- Exact expansion of the sparse adjoint energy into the prime-pair Gram. -/
theorem sparseAdjoint_energy_eq_gram
    (A : S → P → B → ℂ) (b : P → B) (eps : P → ℂ) :
    complexEnergy (sparseAdjointVector A b eps) =
      sparseAdjointGram A b eps := by
  classical
  unfold complexEnergy sparseAdjointGram selectedColumnGram
    sparseAdjointVector sparseAdjointAction
  simp only [map_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset S))]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset P))]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_comm (s := (Finset.univ : Finset P))]
  apply Finset.sum_congr rfl
  intro p' hp'
  simp [mul_assoc, mul_left_comm, mul_comm]

end Erdos687Jacobs.Spine.PAP687
