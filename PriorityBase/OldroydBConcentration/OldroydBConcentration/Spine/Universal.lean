import OldroydBConcentration.Spine.Concentration
import OldroydBConcentration.Spine.Specialization

/-!
When the coefficient of correlation is zero, the path estimates distinguish
runs only by their lengths and final indices. No division by mass or energy
is needed for either the concentration or the universal estimate.
-/

noncomputable section
namespace OldroydBConcentration
open Finset
open scoped Classical

/-- Shift-weighted energy on runs of at least D vertices reaching beyond Hn. -/
def longMass (N : ℕ) (x : ℕ → ℝ) (D H : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, x n * ∑ J ∈ runs N n x,
    if D ≤ J.card ∧ (∃ i ∈ J, H*n < i) then energy x J else 0

theorem longMass_le (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (D H : ℕ) :
    longMass N x D H ≤ A N x * E3 N x := by
  rw [← mass_total N x]
  unfold longMass
  refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (hx n)
  refine sum_le_sum fun J _ => ?_
  split
  · exact le_rfl
  · unfold energy
    exact sum_nonneg fun _ _ => sq_nonneg _

private theorem zero_shift_bound {p : ℕ → ℕ → ℝ} {D H : ℕ} {e d : ℝ}
    (hf : FullBound p 0 e) (hs : ShortBound p D H d)
    (N n : ℕ) (x : ℕ → ℝ) (hn : 0 < n) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) :
    weight p x n (Icc 1 N) ≤
      (1 - d) * (∑ J ∈ runs N n x, energy x J) +
      (e + d) * (∑ J ∈ runs N n x,
        if D ≤ J.card ∧ (∃ i ∈ J, H*n < i) then energy x J else 0) := by
  have hw : (∑ J ∈ runs N n x, weight p x n J) = weight p x n (Icc 1 N) :=
    sum_runs N n x (fun i => p n i * (u x i * u x (i + n))) hn
      (fun i hi => by simp [u, hi])
  rw [← hw, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun J hj => ?_
  by_cases hg : D ≤ J.card ∧ (∃ i ∈ J, H*n < i)
  · rw [if_pos hg]
    linarith only [hf N n x hn hx cut J hj]
  · rw [if_neg hg, mul_zero, add_zero]
    apply hs N n x hn hx cut J hj
    rcases lt_or_ge J.card D with hshort | hlong
    · exact Or.inl hshort
    · exact Or.inr fun i hi => le_of_not_gt fun hfar => hg ⟨hlong, i, hi, hfar⟩

/-- Both size tests are imposed on the same run. -/
theorem concentration_zero {p : ℕ → ℕ → ℝ} {D H : ℕ} {e d : ℝ}
    (hp : Allocation p) (hf : FullBound p 0 e) (hs : ShortBound p D H d)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ 2 * (1 - d) * A N x * E3 N x + 2 * (e + d) * longMass N x D H := by
  calc
    C N x ≤ 2 * ∑ n ∈ Icc 1 N, x n * weight p x n (Icc 1 N) := hp N x hx
    _ ≤ 2 * ((1 - d) * (∑ n ∈ Icc 1 N, x n * ∑ J ∈ runs N n x, energy x J) +
        (e + d) * longMass N x D H) := by
      unfold longMass
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun n hn => ?_
      have h := zero_shift_bound hf hs N n x (mem_Icc.mp hn).1 hx cut
      exact (mul_le_mul_of_nonneg_left h (hx n)).trans (le_of_eq (by ring))
    _ = _ := by
      rw [mass_total N x]
      ring

/-- Discard the run restrictions using nonnegativity of the excess coefficient. -/
theorem universal_bound {p : ℕ → ℕ → ℝ} {D H : ℕ} {e d : ℝ}
    (he : 0 ≤ e) (hd : 0 ≤ d)
    (hp : Allocation p) (hf : FullBound p 0 e) (hs : ShortBound p D H d)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ 2 * (1 + e) * A N x * E3 N x := by
  have h := concentration_zero hp hf hs N x hx cut
  have hm := mul_le_mul_of_nonneg_left (longMass_le N x hx D H) (add_nonneg he hd)
  linarith only [h, hm]

end OldroydBConcentration
end
