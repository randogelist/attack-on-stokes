import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Moment
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Phases
import Mathlib.Tactic.FieldSimp

/-! A linear bound on the number of multiples for the weighted test. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

open Moment

variable {b : ℕ}

def margin (a : Fin b → ℝ) : ℝ :=
  (∑ i, a i) / (4 * (4 * (b : ℝ) + 1)^2)

theorem margin_pos (a : Fin b → ℝ) (h : 0 < ∑ i, a i) : 0 < margin a :=
  div_pos h (by positivity)

private theorem gap {A S d : ℝ} (hd : 0 ≤ d) (hA : 0 < A) (hs : A^2 ≤ d * S) :
    (4*d+1) * (2*A^2) + (4*d+1)^2 * (2*A * (A / (4*(4*d+1)^2))) <
      (4*d+1)^2 / 2 * S := by
  have hm : 0 < 4*d+1 := by positivity
  have hS : 0 < S := pos_of_mul_pos_right ((sq_pos_of_pos hA).trans_le hs) hd
  have he : (4*d+1)^2 * (2*A * (A / (4*(4*d+1)^2))) = A^2/2 := by
    field_simp
    <;> ring
  rw [he]
  have hx := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*(4*d+1)+1 by positivity)
  linarith only [hx, mul_pos (show 0 < 3*d+1 by positivity) hS]

private theorem large_pair (a : Fin b → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hA : 0 < ∑ i, a i) (x : Fin b → ℕ → ℝ) :
    ∃ q ∈ Finset.range (4*b+1), ∃ r ∈ Finset.range (4*b+1),
      q ≠ r ∧ margin a < corr a x q r := by
  let s := Finset.range (4*b+1)
  have hc : (s.card : ℝ) = 4 * (b : ℝ) + 1 := by
    simp [s]
  have hs : (∑ i, a i)^2 ≤ (b : ℝ) * ∑ i, a i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin b => (1:ℝ)) a
  by_contra hn
  have hoff : ∀ q ∈ s, ∀ r ∈ s, q ≠ r → corr a x q r ≤ margin a :=
    fun q hq r hr hne => le_of_not_gt fun h => hn ⟨q,hq,r,hr,hne,h⟩
  have h := (lower s a ha x).trans (upper s a ha x _ (margin_pos a hA).le hoff)
  rw [hc, margin] at h
  exact (gap (Nat.cast_nonneg b) hA hs).not_ge h

private theorem corr_step (a θ : Fin b → ℝ) (N : ℕ) {q r : ℕ} (hr : r ≤ q) :
    corr a (fun i n => ((n * N : ℕ) : ℝ) * θ i) q r = wave a θ ((q-r) * N) := by
  unfold corr wave phase
  rw [Nat.sub_mul, Nat.cast_sub (Nat.mul_le_mul_right N hr)]
  simp only [sub_mul]

private theorem corr_swap (a : Fin b → ℝ) (x : Fin b → ℕ → ℝ) (q r : ℕ) :
    corr a x q r = corr a x r q := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold phase
  rw [← neg_sub (x i r) (x i q), Real.cos_neg]

/-- Each starting index admits a positive aggregate among the first 4b
multiples. Individual cosines are allowed to be negative. -/
theorem weighted_hit (a θ : Fin b → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hA : 0 < ∑ i, a i) (N : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4*b ∧ margin a < wave a θ (k*N) := by
  obtain ⟨q,hq,r,hr,hne,h⟩ :=
    large_pair a ha hA (fun i n => ((n * N : ℕ) : ℝ) * θ i)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [corr_swap, corr_step a θ N hlt.le] at h
    exact ⟨r-q, Nat.sub_pos_of_lt hlt, (Nat.sub_le _ _).trans
      (Finset.mem_range_succ_iff.mp hr), h⟩
  · rw [corr_step a θ N hlt.le] at h
    exact ⟨q-r, Nat.sub_pos_of_lt hlt, (Nat.sub_le _ _).trans
      (Finset.mem_range_succ_iff.mp hq), h⟩

#print axioms align_six
#print axioms weighted_hit

end Secondgen.Admission.OddURH.RadialHeat

end
