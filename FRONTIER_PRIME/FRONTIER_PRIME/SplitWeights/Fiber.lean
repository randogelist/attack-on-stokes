import FRONTIER_PRIME.TripleWeights.Support

/-!
# Reciprocal sums with a prescribed prime support

Removing a single copy of p either preserves the support or deletes p.
Absorbing the first possibility gives the factor 1/(p-1), which is at
most the split sieve factor 1/(p-2).
-/

noncomputable section
namespace FrontierPrime.SW
set_option autoImplicit false

private def singleFiber (J : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 J).filter (fun n => n.primeFactors = s)

private def reciprocalSum (u : Finset ℕ) : ℝ := ∑ n ∈ u, 1 / (n : ℝ)

private theorem reciprocal_nonneg (u : Finset ℕ) : 0 ≤ reciprocalSum u := by
  unfold reciprocalSum
  exact Finset.sum_nonneg fun n _ => div_nonneg zero_le_one (Nat.cast_nonneg n)

private theorem reciprocal_mono {u v : Finset ℕ} (h : u ⊆ v) :
    reciprocalSum u ≤ reciprocalSum v := by
  unfold reciprocalSum
  exact Finset.sum_le_sum_of_subset_of_nonneg h
    (fun n _ _ => div_nonneg zero_le_one (Nat.cast_nonneg n))

private theorem reciprocal_union (u v : Finset ℕ) :
    reciprocalSum (u ∪ v) ≤ reciprocalSum u + reciprocalSum v := by
  unfold reciprocalSum
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (reciprocal_nonneg (u ∩ v))

private theorem reciprocal_empty_support (J : ℕ) :
    reciprocalSum (singleFiber J ∅) ≤ 1 := by
  have hsub : singleFiber J ∅ ⊆ {1} := by
    intro n hn
    unfold singleFiber at hn
    obtain ⟨hi,hf⟩ := Finset.mem_filter.mp hn
    have hpos : 0 < n := (Finset.mem_Icc.mp hi).1
    exact Finset.mem_singleton.mpr
      ((Nat.primeFactors_eq_empty.mp hf).resolve_left hpos.ne')
  exact (reciprocal_mono hsub).trans_eq (by simp [reciprocalSum])

private theorem single_cover (J : ℕ) {p : ℕ} {s : Finset ℕ}
    (hp : Nat.Prime p) (hps : p ∉ s) :
    singleFiber J (insert p s) ⊆
      (singleFiber J (insert p s) ∪ singleFiber J s).image (fun n => p*n) := by
  intro n hn
  unfold singleFiber at hn
  obtain ⟨hi,hf⟩ := Finset.mem_filter.mp hn
  have hd : p ∣ n := Nat.dvd_of_mem_primeFactors (by
    rw [hf]
    exact Finset.mem_insert_self _ _)
  obtain ⟨r,rfl⟩ := hd
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  have hr : r ≠ 0 := by
    intro he
    rw [he, mul_zero] at hl
    omega
  have hle : r ≤ p*r := by
    simpa only [one_mul] using Nat.mul_le_mul_right r (show 1 ≤ p from hp.pos)
  have hri : r ∈ Finset.Icc 1 J := Finset.mem_Icc.mpr ⟨by omega, hle.trans hu⟩
  refine Finset.mem_image.mpr ⟨r,?_,rfl⟩
  rw [Nat.primeFactors_mul hp.ne_zero hr, hp.primeFactors] at hf
  have other (q : ℕ) (hq : q ≠ p) : q ∈ r.primeFactors ↔ q ∈ s := by
    have he : q ∈ ({p} : Finset ℕ) ∪ r.primeFactors ↔ q ∈ insert p s := by rw [hf]
    simpa only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, hq, false_or]
      using he
  apply Finset.mem_union.mpr
  unfold singleFiber
  by_cases hm : p ∈ r.primeFactors
  · left
    refine Finset.mem_filter.mpr ⟨hri,?_⟩
    ext q
    by_cases hq : q = p
    · subst q
      exact iff_of_true hm (Finset.mem_insert_self _ _)
    · simpa only [Finset.mem_insert, hq, false_or] using other q hq
  · right
    refine Finset.mem_filter.mpr ⟨hri,?_⟩
    ext q
    by_cases hq : q = p
    · subst q
      exact iff_of_false hm hps
    · exact other q hq

private theorem reciprocal_image (u : Finset ℕ) {p : ℕ} (hp : Nat.Prime p) :
    reciprocalSum (u.image (fun n => p*n)) = reciprocalSum u / (p : ℝ) := by
  have hinj : Function.Injective (fun n : ℕ => p*n) := by
    intro a b he
    exact mul_left_cancel₀ hp.ne_zero he
  unfold reciprocalSum
  rw [Finset.sum_image hinj.injOn, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro n _
  simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev] <;> ring

private theorem single_step (J : ℕ) {p : ℕ} {s : Finset ℕ}
    (hp : Nat.Prime p) (hps : p ∉ s) (h2 : 2 < p) :
    reciprocalSum (singleFiber J (insert p s)) ≤
      ((p : ℝ)-2)⁻¹ * reciprocalSum (singleFiber J s) := by
  have h2' : (2 : ℝ) < p := by exact_mod_cast h2
  have hp' : (0 : ℝ) < p := by linarith
  have h : reciprocalSum (singleFiber J (insert p s)) ≤
      (reciprocalSum (singleFiber J (insert p s)) + reciprocalSum (singleFiber J s)) /
        (p : ℝ) := by
    refine (reciprocal_mono (single_cover J hp hps)).trans ?_
    rw [reciprocal_image _ hp]
    exact div_le_div_of_nonneg_right (reciprocal_union _ _) hp'.le
  calc
    _ ≤ reciprocalSum (singleFiber J s) / ((p : ℝ)-1) := by
      apply (le_div_iff₀ (by linarith : 0 < (p : ℝ)-1)).mpr
      linarith only [(le_div_iff₀ hp').mp h]
    _ ≤ reciprocalSum (singleFiber J s) / ((p : ℝ)-2) :=
      div_le_div_of_nonneg_left (reciprocal_nonneg _) (sub_pos.mpr h2') (by linarith)
    _ = _ := by rw [div_eq_mul_inv, mul_comm]

/-- The bound also holds when the interval is empty. -/
theorem single_fiber_le (J : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 2 < p) :
    (∑ n ∈ (Finset.Icc 1 J).filter (fun n => n.primeFactors = s), 1 / (n : ℝ)) ≤
      ∏ p ∈ s, ((p : ℝ)-2)⁻¹ := by
  change reciprocalSum (singleFiber J s) ≤ _
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact reciprocal_empty_support J
  | @insert p s hps ih =>
    obtain ⟨hp,h2⟩ := hs p (Finset.mem_insert_self _ _)
    have hs' : ∀ q ∈ s, Nat.Prime q ∧ 2 < q :=
      fun q hq => hs q (Finset.mem_insert.mpr (Or.inr hq))
    have h2' : (2 : ℝ) < p := by exact_mod_cast h2
    rw [Finset.prod_insert hps]
    exact (single_step J hp hps h2).trans
      (mul_le_mul_of_nonneg_left (ih hs') (inv_nonneg.mpr (sub_pos.mpr h2').le))

end FrontierPrime.SW
end
