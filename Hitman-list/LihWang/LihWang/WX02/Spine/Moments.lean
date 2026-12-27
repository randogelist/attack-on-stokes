import LihWang.WX02.Spine.Stages
import LihWang.WX02.Spine.Diffuse

/-! The diffuse alternative of §45. From the matrix margins, derive
the fourth-moment estimate required for the transfer (100) → (98). -/

noncomputable section
namespace LihWang.WX02
open Finset
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

def cubeMass (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j)^3

/-- Squared Frobenius norm of the Gram matrix of A−J. -/
def fourth (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ k, ∑ i, (∑ j, (A i j - J n i j) * (A k j - J n k j))^2

theorem variance_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ variance A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem stochastic_contraction (hA : DS A) (v : Fin n → ℝ) :
    (∑ i, (∑ j, A i j * v j)^2) ≤ ∑ j, (v j)^2 := by
  calc
    _ ≤ ∑ i, ∑ j, A i j * (v j)^2 := by
      refine Finset.sum_le_sum ?_
      intro i _
      let s := ∑ j, A i j * v j
      have ht (j : Fin n) :
          A i j * v j * (2*s) - A i j * s^2 ≤ A i j * (v j)^2 := by
        linarith only [mul_nonneg (hA.1 i j) (sq_nonneg (v j - s))]
      have h := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => ht j)
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hA.2.1 i] at h
      change s^2 ≤ _
      change s * (2*s) - 1 * s^2 ≤ _ at h
      linarith only [h]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [← Finset.sum_mul, hA.2.2 j, one_mul]

theorem fourth_le_variance (hn : 0 < n) (hA : DS A) : fourth A ≤ variance A := by
  unfold fourth variance
  refine Finset.sum_le_sum ?_
  intro k _
  have hz : (∑ j, (A k j - J n k j)) = 0 := by
    have hne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [Finset.sum_sub_distrib, hA.2.1 k]
    simp [J, nsmul_eq_mul, hne]
  refine le_trans ?_ (stochastic_contraction hA (fun j => A k j - J n k j))
  apply le_of_eq
  refine Finset.sum_congr rfl ?_
  intro i _
  have hzero : (∑ j, J n i j * (A k j - J n k j)) = 0 := by
    change (∑ j, ((1 : ℝ) / n) * (A k j - J n k j)) = 0
    rw [← Finset.mul_sum, hz, mul_zero]
  simp only [sub_mul, Finset.sum_sub_distrib, hzero, sub_zero]

def cost (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  diffuseCost (variance A) (fourth A) (cubeMass A) (1 + variance A) n

/-- (33) is converted to the arithmetic chord for small positive t.
G15 is needed only on the remaining subinterval. -/
structure DiffuseEstimates (A : Matrix (Fin n) (Fin n) ℝ) : Prop where
  short : ∀ t : ℝ, 0 < t → t ≤ 1 / 7 →
    Real.log (profile A t) ≤ t * Real.log (profile A 1)
  upper : ∀ t : ℝ, 1 / 7 ≤ t → t ≤ 1 / 2 →
    Real.log (profile A t) / (2 * t) ≤ cost A

def VarianceTarget (S : Stages A) : Prop :=
  cubeMass A ≤ variance A / 20 ∧
  250 * (1 + variance A) ≤ (n : ℝ) * variance A ∧
  68 / 100 * variance A ≤ 2 * level A S.tilt n + ∑ r ∈ range (n+1), S.weight r

theorem variance_to_gate (hn : 0 < n) (hA : DS A) {S : Stages A}
    (h : VarianceTarget S) : 2 * Real.exp (cost A) - 1 ≤ Real.exp S.value := by
  obtain ⟨hγ, hnV, hv⟩ := h
  exact diffuse_gate_of_energy (variance_nonneg A) (fourth_le_variance hn hA) hγ
    (Nat.cast_pos.mpr hn) hnV (S.of_variance hv)

theorem diffuse_matrix (hn : 0 < n) (S : Stages A) (h : DiffuseEstimates A)
    (hg : 2 * Real.exp (cost A) - 1 ≤ Real.exp S.value) : HalfChord A := by
  intro t ht hu
  rcases ht.eq_or_lt with he | hp
  · subst t
    simp [line_zero, d]
  apply of_profile_le hn
  rcases le_total t (1 / 7) with hsmall | hlarge
  · have hh : Real.log (profile A t) / (2 * t) ≤ Real.log (profile A 1) / 2 := by
      apply (div_le_iff₀ (by linarith : 0 < 2 * t)).mpr
      linarith only [h.short t hp hsmall]
    exact diffuse_chord ht hu (diffuse_exp_upper hp hh)
      (Real.exp_log S.endpoint_pos).le (diffuse_gate_of_double_le (by linarith))
  · exact diffuse_chord ht hu (diffuse_exp_upper hp (h.upper t hlarge hu))
      S.lower hg

theorem diffuse_matrix_of_variance (hn : 0 < n) (hA : DS A) (S : Stages A)
    (h : DiffuseEstimates A) (hv : VarianceTarget S) : HalfChord A :=
  diffuse_matrix hn S h (variance_to_gate hn hA hv)

end LihWang.WX02
