import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A10 — Fredholm determinant first variation

The first formalization layer is a finite-dimensional Jacobi identity.
The determinant and trace maps are explicit parameters at this boundary;
the theorem below specializes both parameters to the Matrix operations.
The trace-class Fredholm extension remains a distinct analytic problem.
-/

noncomputable section

namespace Secondgen.Foundations.A10

def determinantCurve {n : ℕ}
    (determinant : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  determinant (1 + t • K)

def JacobiAtIdentity {n : ℕ}
    (determinant trace : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  HasDerivAt (determinantCurve determinant K) (trace K) 0

private theorem moved_outside {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : σ ≠ 1)
    (i : Fin n) : ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra hn
  have fixed : ∀ j, j ≠ i → σ j = j := by
    intro j hj
    by_contra hne
    exact hn ⟨j, hj, hne⟩
  apply h
  apply Equiv.ext
  intro j
  change σ j = j
  by_cases hj : j = i
  · subst j
    by_contra hi
    exact hi (σ.injective (fixed (σ i) hi))
  · exact fixed j hj

/-- Only the identity permutation contributes a linear term. -/
theorem jacobi_matrix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    JacobiAtIdentity Matrix.det Matrix.trace K := by
  classical
  let a := fun (σ : Equiv.Perm (Fin n)) (i : Fin n) (t : ℝ) =>
    (1 + t • K : Matrix (Fin n) (Fin n) ℝ) (σ i) i
  let w := fun σ : Equiv.Perm (Fin n) => ((Equiv.Perm.sign σ : ℤ) : ℝ)
  let d := fun σ : Equiv.Perm (Fin n) =>
    ∑ i, (∏ j ∈ Finset.univ.erase i, a σ j 0) • K (σ i) i
  have ha (σ : Equiv.Perm (Fin n)) (i : Fin n) :
      HasDerivAt (a σ i) (K (σ i) i) 0 := by
    simpa [a, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (K (σ i) i)).const_add
        ((1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i))
  have hp (σ : Equiv.Perm (Fin n)) :
      HasDerivAt (fun t => ∏ i, a σ i t) (d σ) 0 :=
    HasDerivAt.fun_finsetProd (u := Finset.univ) (f := a σ)
      (f' := fun i => K (σ i) i) (fun i _ => ha σ i)
  have hd : ∑ σ, w σ * d σ = Matrix.trace K := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · have hdiag (j : Fin n) : a (1 : Equiv.Perm (Fin n)) j 0 = 1 := by
        change (1 + (0 : ℝ) • K : Matrix (Fin n) (Fin n) ℝ) j j = 1
        simp [Matrix.one_apply]
      simp [w, d, hdiag, Matrix.trace, Matrix.diag_apply]
    · intro σ _ hσ
      have hz : d σ = 0 := by
        unfold d
        apply Finset.sum_eq_zero
        intro i _
        obtain ⟨j, hji, hj⟩ := moved_outside σ hσ i
        have hprod : (∏ k ∈ Finset.univ.erase i, a σ k 0) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          simp [a, Matrix.one_apply, hj]
        rw [hprod, zero_smul]
      rw [hz, mul_zero]
    · simp
  unfold JacobiAtIdentity determinantCurve
  rw [← hd]
  simp only [Matrix.det_apply']
  exact HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun σ t => w σ * ∏ i, a σ i t) (A' := fun σ => w σ * d σ)
    (fun σ _ => (hp σ).const_mul (w σ))

/-- Translate the identity formula by factoring out the fixed invertible matrix. -/
theorem jacobiAtUnit {n : ℕ} (A K : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) :
    HasDerivAt (fun t : ℝ => (A + t • K).det) (A.det * (A⁻¹ * K).trace) 0 := by
  have h := jacobi_matrix (A⁻¹ * K)
  unfold JacobiAtIdentity determinantCurve at h
  have heq : (fun t : ℝ => (A + t • K).det) =
      (fun t : ℝ => A.det * (1 + t • (A⁻¹ * K)).det) := by
    funext t
    rw [← Matrix.det_mul, mul_add, mul_one, mul_smul_comm,
      Matrix.mul_nonsing_inv_cancel_left A K hA]
  rw [heq]
  exact h.const_mul A.det

end Secondgen.Foundations.A10

end
