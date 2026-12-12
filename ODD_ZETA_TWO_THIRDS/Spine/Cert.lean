import Spine.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order

/-!
# BX09. Finite lower bound and rational index selection

The selector uses only the finite index set and the rational truncations.
The estimates on the real values enter the proof of its certificate.
-/

namespace OddZetaTwoThirds

/-- [LB] A lower bound on the magnitude of the weighted sum supplies an
index whose value has magnitude at least A divided by twice the weight. -/
theorem bx09_lb {J : Finset ℕ} {u vals : ℕ → ℝ} {A : ℝ}
    (hA : 0 < A) (hsum : A / 2 ≤ |∑ j ∈ J, u j * vals j|) :
    0 < A / (2 * ∑ j ∈ J, |u j|) ∧
      ∃ j ∈ J, A / (2 * ∑ k ∈ J, |u k|) ≤ |vals j| := by
  have hJ : J.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty, abs_zero] at hsum
    linarith
  obtain ⟨j, hj, hmax⟩ := J.exists_max_image (fun k => |vals k|) hJ
  have h : A / 2 ≤ (∑ k ∈ J, |u k|) * |vals j| := by
    calc
      A / 2 ≤ |∑ k ∈ J, u k * vals k| := hsum
      _ ≤ ∑ k ∈ J, |u k * vals k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ J, |u k| * |vals j| := by
        refine Finset.sum_le_sum ?_
        intro k hk
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hmax k hk) (abs_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hB : 0 < ∑ k ∈ J, |u k| := by
    apply lt_of_not_ge
    intro hn
    have hnp := mul_nonpos_of_nonpos_of_nonneg hn (abs_nonneg (vals j))
    linarith only [h, hnp, hA]
  have hden : 0 < 2 * ∑ k ∈ J, |u k| := mul_pos (by norm_num) hB
  refine ⟨div_pos hA hden, j, hj, (div_le_iff₀ hden).mpr ?_⟩
  nlinarith only [h]

/-- In [J] the scaled first term is M and the scaled sum of later terms
is R. A tail of at most half the first magnitude suffices for [LB]. -/
theorem bx09_lb_of_tail {J : Finset ℕ} {u vals : ℕ → ℝ} {M R : ℝ}
    (hM : M ≠ 0) (hR : |R| ≤ |M| / 2)
    (heq : ∑ j ∈ J, u j * vals j = M + R) :
    0 < |M| / (2 * ∑ j ∈ J, |u j|) ∧
      ∃ j ∈ J, |M| / (2 * ∑ k ∈ J, |u k|) ≤ |vals j| := by
  refine bx09_lb (J := J) (u := u) (vals := vals) (A := |M|) (abs_pos.mpr hM) ?_
  rw [heq]
  have ht := abs_sub (M + R) R
  rw [add_sub_cancel_right] at ht
  linarith only [ht, hR]

private def rationalMaxima (J : Finset ℕ) (S : ℕ → ℚ) : Finset ℕ :=
  J.filter (fun j => ∀ k ∈ J, |S k| ≤ |S j|)

private theorem rationalMaxima_nonempty {J : Finset ℕ} (S : ℕ → ℚ) (hJ : J.Nonempty) :
    (rationalMaxima J S).Nonempty := by
  obtain ⟨j, hj, hm⟩ := J.exists_max_image (fun k => |S k|) hJ
  exact ⟨j, Finset.mem_filter.mpr ⟨hj, hm⟩⟩

/-- Least index maximizing the absolute rational truncation. -/
def bx09Index (J : Finset ℕ) (S : ℕ → ℚ) (hJ : J.Nonempty) : ℕ :=
  (rationalMaxima J S).min' (rationalMaxima_nonempty S hJ)

theorem bx09Index_spec (J : Finset ℕ) (S : ℕ → ℚ) (hJ : J.Nonempty) :
    bx09Index J S hJ ∈ J ∧
    (∀ k ∈ J, |S k| ≤ |S (bx09Index J S hJ)|) ∧
    (∀ i ∈ J, (∀ k ∈ J, |S k| ≤ |S i|) → bx09Index J S hJ ≤ i) := by
  have hm := Finset.min'_mem (rationalMaxima J S) (rationalMaxima_nonempty S hJ)
  unfold rationalMaxima at hm
  obtain ⟨hj, hmax⟩ := Finset.mem_filter.mp hm
  refine ⟨hj, hmax, ?_⟩
  intro i hi h
  exact Finset.min'_le (rationalMaxima J S) i (Finset.mem_filter.mpr ⟨hi, h⟩)

/-- [CERT] The least rational maximizer gives a strictly positive lower
endpoint and an upper endpoint below eps. Both endpoints are rational. -/
theorem bx09_cert {J : Finset ℕ} {vals : ℕ → ℝ} {S : ℕ → ℚ}
    {tau : ℚ} {eps beta : ℝ}
    (hbeta : 0 < beta) (hlb : ∃ k ∈ J, beta ≤ |vals k|)
    (hsize : ∀ k ∈ J, |vals k| < eps / 4)
    (herr : ∀ k ∈ J, |(S k : ℝ) - vals k| ≤ (tau : ℝ))
    (htb : 2 * (tau : ℝ) < beta) (hte : 4 * (tau : ℝ) < eps) :
    ∃ j ∈ J, (∀ k ∈ J, |S k| ≤ |S j|) ∧
      (∀ i ∈ J, (∀ k ∈ J, |S k| ≤ |S i|) → j ≤ i) ∧
      0 < |S j| - tau ∧
      ((|S j| - tau : ℚ) : ℝ) ≤ |vals j| ∧
      |vals j| ≤ ((|S j| + tau : ℚ) : ℝ) ∧
      ((|S j| + tau : ℚ) : ℝ) < eps := by
  obtain ⟨k, hk, hkbeta⟩ := hlb
  have hJ : J.Nonempty := ⟨k, hk⟩
  let j := bx09Index J S hJ
  obtain ⟨hj, hmax, hleast⟩ := bx09Index_spec J S hJ
  have bounds (i : ℕ) (hi : i ∈ J) :
      (↑|S i| : ℝ) - (tau : ℝ) ≤ |vals i| ∧
      |vals i| ≤ (↑|S i| : ℝ) + (tau : ℝ) := by
    rw [Rat.cast_abs]
    have h := abs_le.mp ((abs_abs_sub_abs_le_abs_sub (S i : ℝ) (vals i)).trans (herr i hi))
    constructor <;> linarith only [h.1, h.2]
  have hkj : (↑|S k| : ℝ) ≤ (↑|S j| : ℝ) := Rat.cast_le.mpr (hmax k hk)
  have hpos : 0 < |S j| - tau := by
    apply (Rat.cast_pos (K := ℝ)).mp
    rw [Rat.cast_sub]
    linarith only [htb, hkbeta, (bounds k hk).2, hkj]
  refine ⟨j, hj, hmax, hleast, hpos, ?_, ?_, ?_⟩
  · rw [Rat.cast_sub]
    exact (bounds j hj).1
  · rw [Rat.cast_add]
    exact (bounds j hj).2
  · rw [Rat.cast_add]
    have heps : 0 < eps := by linarith only [hbeta, hkbeta, hsize k hk]
    linarith only [heps, hte, (bounds j hj).1, hsize j hj]

end OddZetaTwoThirds
