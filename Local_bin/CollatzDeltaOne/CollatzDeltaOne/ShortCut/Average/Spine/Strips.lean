import CollatzDeltaOne.Spine.Assemble
import CollatzDeltaOne.Spine.Cut

/-!
The finite averaging step for the shorter inverse cut. All lengths are
half-open intervals. No premise about convergence at individual nodes
is used. The analytic input in the companion derivation is StripBound.
-/
namespace CollatzDeltaOne.ShortCut.Average

open Finset Filter
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

def part (s t k : ℕ) : ℝ :=
  ∑ n ∈ Inverse.layer (s+t),
    if Inverse.odds t n = k then Inverse.factor t n else 0

def strip (s k : ℕ) : ℝ := ∑ t ∈ Ico k (8*k), part s t k

def StripBound (s k₀ : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → (1:ℝ)/5 ≤ strip s k

theorem part_nonneg (s t k : ℕ) : 0 ≤ part s t k := by
  unfold part
  refine sum_nonneg fun n _ => ?_
  split
  · exact Inverse.factor_nonneg _ _
  · exact le_rfl

theorem strip_nonneg (s k : ℕ) : 0 ≤ strip s k :=
  Finset.sum_nonneg fun t _ => part_nonneg s t k

private theorem scale (s t n : ℕ) :
    Inverse.factor t n ≤ 2^s * Inverse.factor (s+t) n := by
  rw [Inverse.factor_cut, ← mul_assoc]
  have h : (1:ℝ) ≤ 2^s * Inverse.factor s (CollatzAP.orbit t n) := by
    unfold Inverse.factor
    rw [mul_comm, div_mul_cancel₀ _ (by positivity : (2:ℝ)^s ≠ 0)]
    exact one_le_pow₀ (by norm_num)
  exact le_mul_of_one_le_left (Inverse.factor_nonneg _ _) h

/-- At fixed length the number of odd departures is single-valued. -/
theorem part_sum_le (s t : ℕ) (K : Finset ℕ) :
    ∑ k ∈ K, part s t k ≤ 2^s * Inverse.weight (s+t) := by
  unfold part Inverse.weight
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun n _ => ?_
  change (∑ k ∈ K, if Inverse.odds t n = k then Inverse.factor t n else 0)
    ≤ (2:ℝ)^s * Inverse.factor (s+t) n
  refine le_trans ?_ (scale s t n)
  by_cases hn : Inverse.odds t n ∈ K
  · rw [sum_eq_single_of_mem (f := fun k =>
        if Inverse.odds t n = k then Inverse.factor t n else 0)
        _ hn (fun _ _ hne => if_neg (Ne.symm hne))]
    simp
  · rw [sum_eq_zero]
    · exact Inverse.factor_nonneg _ _
    · intro k hk
      have hne : Inverse.odds t n ≠ k := by
        intro he
        rw [he] at hn
        exact hn hk
      exact if_neg hne

/-- The factor 15 is the number of lengths per unit of R, after
enlarging the individual ranges [k,8k) to a common range. -/
theorem averaged {s k₀ : ℕ} (h : StripBound s k₀) {R : ℕ} (hr : k₀ ≤ R) :
    (R:ℝ)/5 ≤ ∑ t ∈ Ico R (16*R), (2:ℝ)^s * Inverse.weight (s+t) := by
  calc
    _ = ∑ _k ∈ Ico R (2*R), (1:ℝ)/5 := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2*R-R = R by omega]
      ring
    _ ≤ ∑ k ∈ Ico R (2*R), strip s k :=
      sum_le_sum fun k hk => h k (hr.trans (mem_Ico.mp hk).1)
    _ ≤ ∑ k ∈ Ico R (2*R), ∑ t ∈ Ico R (16*R), part s t k := by
      refine sum_le_sum fun k hk => ?_
      unfold strip
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        rw [mem_Ico] at hk ht ⊢
        omega
      · exact fun t _ _ => part_nonneg _ _ _
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun t _ => part_sum_le s t _

def floorAt (s : ℕ) : ℝ := 1 / (75 * (2:ℝ)^s)

theorem large_length {s k₀ : ℕ} (h : StripBound s k₀) {R : ℕ}
    (hr : k₀ ≤ R) (hp : 0 < R) :
    ∃ t ∈ Ico R (16*R), floorAt s ≤ Inverse.weight (s+t) := by
  by_contra! hsmall
  have ht : ∀ t ∈ Ico R (16*R), (2:ℝ)^s * Inverse.weight (s+t) < 1/75 := by
    intro t hmem
    have hh := hsmall t hmem
    unfold floorAt at hh
    have h1 := (lt_div_iff₀ (by positivity : (0:ℝ) < 75*2^s)).mp hh
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 75)]
    calc
      _ = Inverse.weight (s+t) * (75 * (2:ℝ)^s) := by ring
      _ < 1 := h1
  have hmem : R ∈ Ico R (16*R) := mem_Ico.mpr (by omega)
  have hc : (∑ t ∈ Ico R (16*R), (2:ℝ)^s * Inverse.weight (s+t)) <
      ∑ _t ∈ Ico R (16*R), (1:ℝ)/75 :=
    sum_lt_sum (fun t hmt => (ht t hmt).le) ⟨R,hmem,ht R hmem⟩
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 16*R-R = 15*R by omega,
    Nat.cast_mul, Nat.cast_ofNat] at hc
  have he : (15:ℝ) * (R:ℝ) * (1/75) = (R:ℝ)/5 := by ring
  rw [he] at hc
  exact (not_lt_of_ge (averaged h hr)) hc

theorem frequently_large {s k₀ : ℕ} (h : StripBound s k₀) :
    ∃ᶠ t : ℕ in atTop, floorAt s ≤ Inverse.weight t := by
  refine frequently_atTop.2 ?_
  intro N
  obtain ⟨t,ht,ht'⟩ := large_length h (R := k₀+N+1) (by omega) (by omega)
  have hn := (mem_Ico.mp ht).1
  exact ⟨s+t, by omega, ht'⟩

end
end CollatzDeltaOne.ShortCut.Average
