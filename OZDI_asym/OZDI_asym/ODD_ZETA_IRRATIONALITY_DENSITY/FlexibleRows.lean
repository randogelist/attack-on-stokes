import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.OddRowModel
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Real.Cardinality

/-!
# What the two odd rows leave undetermined

The model sequence need not be a sequence of values of a Dirichlet series.
All the equalities below are for the indicated binomial sums only.
-/

noncomputable section

namespace Secondgen.Admission.Anchored

open OZDIAsym.OddDensity

def OddRows (y : ℕ → ℝ) : Prop :=
  ∀ m : ℕ,
    HasSum (fun j : ℕ => ((2*j+2).choose (2*m+1) : ℝ) *
      (1/2:ℝ)^(2*j+2) * y j) (1/(3:ℝ)^(2*m+2)) ∧
    HasSum (fun j : ℕ => ((2*j+2).choose (2*m+1) : ℝ) * y j)
      ((1+1/(2:ℝ)^(2*m+2))/2)

theorem model_rows (k : ℕ) (c t : ℝ) : OddRows (model k c t) := by
  intro m
  have addWave (s : ℝ) (hs : s = 1/2 ∨ s = 1) (R : ℝ)
      (hR : HasSum (fun j : ℕ => ((2*j+2).choose (2*m+1) : ℝ) *
        s^(2*j+2) * centered j) R) :
      HasSum (fun j : ℕ => ((2*j+2).choose (2*m+1) : ℝ) *
        s^(2*j+2) * model k c t j) R := by
    have hh := (hR.add ((pi_row m s hs).mul_left c)).add
      ((direction_row k m s hs).mul_left t)
    simp only [mul_zero, add_zero] at hh
    refine hh.congr_fun ?_
    intro j
    unfold model
    ring
  refine ⟨addWave _ (Or.inl rfl) _ (dyadic_centered m), ?_⟩
  simpa only [one_pow, mul_one] using
    addWave 1 (Or.inr rfl) ((1+1/(2:ℝ)^(2*m+2))/2)
      (by simpa only [one_pow, mul_one] using full_centered m)

theorem model_small_exception (k : ℕ) (c : ℝ) :
    Set.Countable {t : ℝ | ∃ j : ℕ, j ≠ k ∧ IsAlgebraic ℚ (1 + model k c t j)} := by
  let bad (j : ℕ) := {t : ℝ | j ≠ k ∧ IsAlgebraic ℚ (1 + model k c t j)}
  have hb (j : ℕ) : (bad j).Countable := by
    by_cases hj : j = k
    · simp [bad, hj]
    have hi : Function.Injective (fun t => 1 + model k c t j) := by
      intro a b hab
      exact mul_right_cancel₀ (direction_ne hj) (add_left_cancel (add_left_cancel hab))
    exact ((Algebraic.countable ℚ ℝ).preimage hi).mono fun _ ht => ht.2
  exact (Set.countable_iUnion hb).mono fun _ ht => Set.mem_iUnion.mpr ht

theorem choose_site (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ c : ℝ, |c| < δ ∧ ∃ q : ℚ, ∀ t : ℝ,
      model k c t k = (q : ℝ) ∧ centered k < model k c t k := by
  have hw := wave_pi_ne k
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn
    (lt_add_of_pos_right (centered k) (mul_pos hd (abs_pos.mpr hw)))
  refine ⟨((q:ℝ) - centered k) / wave (2*Real.pi) k, ?_, q, ?_⟩
  · rw [abs_div, abs_of_pos (sub_pos.mpr hq), div_lt_iff₀ (abs_pos.mpr hw)]
    linarith only [hq']
  · intro t
    rw [model, direction_zero, mul_zero, add_zero, div_mul_cancel₀ _ hw,
      add_sub_cancel]
    exact ⟨rfl, hq⟩

/-- All odd identities, arbitrary relative accuracy, and transcendence away
from any one prescribed rational site are compatible. When the original
values have infinite rational rank, so do the perturbed ones. -/
theorem flexible_odd_rows (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ y : ℕ → ℝ, OddRows y ∧
      (∀ j, 0 < y j ∧ |y j - centered j| < ε * centered j) ∧
      (∃ q : ℚ, 1 + y k = (q : ℝ)) ∧ centered k < y k ∧
      (∀ j, j ≠ k → Transcendental ℚ (1 + y j)) ∧
      (CX_BR → InfiniteRank y) := by
  classical
  obtain ⟨δ, hd, hb⟩ := relative_bound (wave_bound (2*Real.pi)) (direction_bound k)
    (lt_min he zero_lt_one)
  obtain ⟨c, hc, q, hq⟩ := choose_site k hd
  have hr : Set.Countable {t : ℝ | ¬ (CX_BR → InfiniteRank (model k c t))} := by
    by_cases hBR : CX_BR
    · exact (model_rank hBR k c).mono fun _ ht h => ht (fun _ => h)
    · simp [hBR]
  have hcoun := hr.union (model_small_exception k c)
  have pick {s : Set ℝ} (hs : s.Countable) : ∃ t ∈ Set.Ioo (-δ) δ, t ∉ s :=
    Set.not_subset.mp fun h => (neg_lt_self hd).not_ge (Cardinal.Real.Ioo_countable_iff.mp (hs.mono h))
  obtain ⟨t, ht, hgood⟩ := pick hcoun
  refine ⟨model k c t, model_rows k c t, ?_, ⟨1+q, ?_⟩, (hq t).2, ?_, ?_⟩
  · intro j
    have h := hb c t hc (abs_lt.mpr ht) j
    have hj : 0 < centered j := by
      exact lt_of_lt_of_le (by positivity) (first_site_le_centered j)
    have h₁ := mul_le_mul_of_nonneg_right (min_le_right ε 1) hj.le
    have h₂ := mul_le_mul_of_nonneg_right (min_le_left ε 1) hj.le
    rw [model, add_assoc, add_sub_cancel_left]
    exact ⟨by linarith only [(abs_lt.mp h).1, h₁], h.trans_le h₂⟩
  · rw [(hq t).1, Rat.cast_add, Rat.cast_one]
  · intro j hj halg
    exact hgood (Or.inr ⟨j, hj, halg⟩)
  · exact of_not_not fun h => hgood (Or.inl h)

#print axioms model_rows
#print axioms flexible_odd_rows

end Secondgen.Admission.Anchored

end
