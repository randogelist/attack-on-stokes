import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHLogCover
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHLog
import Mathlib.Data.Nat.Log

/-!
# Testing positive prefix sums on sets of logarithmic density

The test set can change when the requested power changes. A density
strictly above 1/d pays for widening a cutoff N to at most N^d.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter OZDIAsym.LogarithmicDensity

def PrefixSmall (u : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    (∑ k ∈ Finset.range (2^n), u k) ≤ C * ((2:ℝ)^n)^ε

/-- R N y states that a test at cutoff N succeeds with allowance y. -/
def FrequentTest (R : ℕ → ℝ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧ ∃ C : ℝ, 0 ≤ C ∧
    1 / (d:ℝ) < logLower (fun N => R N (C * (N:ℝ)^(ε / d)))

variable {u : ℕ → ℝ}

theorem prefix_mono (hu : ∀ i, 0 ≤ u i) {N M : ℕ} (h : N ≤ M) :
    (∑ i ∈ Finset.range N, u i) ≤ ∑ i ∈ Finset.range M, u i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ => hu i)

theorem PrefixSmall.all (h : PrefixSmall u) (hu : ∀ i, 0 ≤ u i) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, (∑ i ∈ Finset.range M, u i) ≤ C * (M:ℝ)^ε := by
  obtain ⟨C,hC,hc⟩ := h ε hε
  refine ⟨C * (2:ℝ)^ε, by positivity, ?_⟩
  intro M
  by_cases hm : M = 0
  · subst M
    rw [Finset.sum_range_zero]
    positivity
  let n := Nat.log 2 M
  have h₁ : M < 2^(n+1) := Nat.lt_pow_succ_log_self one_lt_two M
  have h₂ : (2:ℝ)^n ≤ (M:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hm
  refine ((prefix_mono hu h₁.le).trans (hc (n+1))).trans ?_
  rw [pow_succ', Real.mul_rpow zero_le_two (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) h₂ hε.le) (by positivity)) hC

theorem frequent_of_logLower {P : ℕ → Prop} (hp : 0 < logLower P)
    {R : ℕ → ℝ → Prop}
    (h : ∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ N : ℕ in atTop, P N → R N (C * (N:ℝ)^t)) : FrequentTest R := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1 / logLower P)
  have hd' := (one_div_pos.mpr hp).trans hd
  intro ε hε
  obtain ⟨C,hC,hc⟩ := h (ε / d) (div_pos hε hd')
  exact ⟨d, Nat.cast_pos.mp hd', C, hC, lt_of_lt_of_le ((one_div_lt hd' hp).mpr hd)
    (Anchored.logLower_mono_tail hc)⟩

/-- The measured sum is allowed an additive error with subpower growth.
Only the quantity being bounded needs monotonicity in the cutoff. -/
theorem prefix_of_frequent {R : ℕ → ℝ → Prop} (hu : ∀ i, 0 ≤ u i)
    {e : ℕ → ℝ} (he : ∀ i, 0 ≤ e i) (hs : PrefixSmall e)
    (transfer : ∀ N y, R N y →
      (∑ i ∈ Finset.range N, u i) ≤ 2*y + ∑ i ∈ Finset.range N, e i)
    (h : FrequentTest R) : PrefixSmall u := by
  intro ε hε
  obtain ⟨d,hd,C,hC,hc⟩ := h ε hε
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have ht := div_pos hε hd'
  obtain ⟨D,hD,he'⟩ := hs.all he _ ht
  obtain ⟨L,hL⟩ := eventually_atTop.mp (log_cover_of_margin hd hc)
  let B := ∑ i ∈ Finset.range L, u i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hu i
  refine ⟨B + (2*C+D), by positivity, ?_⟩
  intro n
  have hn : 1 ≤ ((2:ℝ)^n)^ε := Real.one_le_rpow (one_le_pow₀ one_le_two) hε.le
  rw [add_mul]
  rcases le_total (2^n) L with hnL | hnL
  · exact (prefix_mono hu hnL).trans
      ((le_mul_of_one_le_right hB hn).trans (le_add_of_nonneg_right (by positivity)))
  obtain ⟨M,hl,hr,hM⟩ := hL _ hnL
  have hpow : (M:ℝ)^(ε / d) ≤ ((2:ℝ)^n)^ε := by
    have hr' : (M:ℝ) ≤ ((2:ℝ)^n)^d := by exact_mod_cast hr
    refine (Real.rpow_le_rpow (by positivity) hr' ht.le).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity), mul_div_cancel₀ _ hd'.ne']
  refine ((prefix_mono hu hl).trans (transfer M _ hM)).trans ?_
  refine le_trans (add_le_add le_rfl (he' M)) ?_
  rw [← mul_assoc, ← add_mul]
  exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans
    (le_add_of_nonneg_left (by positivity))

theorem prefix_of_frequent_direct (hu : ∀ i, 0 ≤ u i)
    (h : FrequentTest (fun N y => (∑ i ∈ Finset.range N, u i) ≤ y)) :
    PrefixSmall u := by
  have hz : PrefixSmall (fun _ => 0) := by
    exact fun _ _ => ⟨0, le_rfl, fun _ => by simp⟩
  refine prefix_of_frequent hu (fun _ => le_rfl) hz ?_ h
  intro N y hy
  have h0 := Finset.sum_nonneg (s := Finset.range N) fun i _ => hu i
  simp only [Finset.sum_const_zero, add_zero]
  linarith only [h0, hy]

#print axioms PrefixSmall.all
#print axioms frequent_of_logLower
#print axioms prefix_of_frequent

end Secondgen.Admission.OddURH

end
