import Mathlib

/-!
Weight lost when deleting every prefix that conflicts with a shorter one.
For each fixed shorter prefix, the charged lengths are distinct. A deleted
prefix may be charged by more than one shorter prefix.
-/
noncomputable section
namespace CollatzDeltaOne.Ridge
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

private def toll (n : ℕ) : ℝ := (3:ℝ)^7 / 2^n

private theorem toll_double (n : ℕ) : toll (n+1) + toll (n+1) = toll n := by
  unfold toll
  rw [pow_succ (2:ℝ) n]
  field_simp
  <;> ring

/-- Finite geometric sum, starting at gap 25. -/
private theorem toll_sum (n : ℕ) :
    (∑ k ∈ range n, toll (k+25)) + toll (n+24) = toll 24 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_assoc]
    change (∑ k ∈ range n, toll (k+25)) +
      (toll (n+24+1) + toll (n+24+1)) = toll 24
    rw [toll_double]
    exact ih

private theorem toll_bound (V : Finset ℕ) (e : ℕ → ℕ)
    (he : Set.InjOn e (↑V : Set ℕ)) :
    (∑ j ∈ V, toll (e j + 25)) ≤ toll 24 := by
  have hsub : V.image e ⊆ range (V.sup e + 1) := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := e) hj))
  calc
    _ = ∑ k ∈ V.image e, toll (k+25) := by rw [sum_image he]
    _ ≤ ∑ k ∈ range (V.sup e + 1), toll (k+25) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold toll; positivity)
    _ ≤ toll 24 := by
      exact (le_add_of_nonneg_right
        (by unfold toll; positivity : 0 ≤ toll (V.sup e + 1 + 24))).trans_eq
          (toll_sum (V.sup e + 1))

private theorem row_bound (V : Finset ℕ) (b : ℕ → ℝ) (i : ℕ) (hi : 0 ≤ b i)
    (d : ℕ → ℕ) (hd : Set.InjOn d (↑V : Set ℕ))
    (hV : ∀ j ∈ V, 24 < d j ∧ b j ≤ b i * ((3:ℝ)^7 / 2^(d j))) :
    (∑ j ∈ V, b j) ≤ toll 24 * b i := by
  let e : ℕ → ℕ := fun j => d j - 25
  have hgap (j : ℕ) (hj : j ∈ V) : e j + 25 = d j :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (hV j hj).1)
  have he : Set.InjOn e (↑V : Set ℕ) := by
    intro j hj k hk hjk
    apply hd hj hk
    exact (hgap j hj).symm.trans ((congrArg (fun n : ℕ => n + 25) hjk).trans (hgap k hk))
  calc
    _ ≤ ∑ j ∈ V, b i * toll (e j + 25) := by
      refine sum_le_sum ?_
      intro j hj
      rw [hgap j hj]
      exact (hV j hj).2
    _ = b i * ∑ j ∈ V, toll (e j + 25) := by rw [mul_sum]
    _ ≤ b i * toll 24 := mul_le_mul_of_nonneg_left (toll_bound V e he) hi
    _ = _ := mul_comm _ _

/-- A union bound over all possible shorter prefixes pays the geometric
tail once per row. No injectivity across rows is required. -/
theorem prune_weight (U : Finset ℕ) (b : ℕ → ℝ) (bad : ℕ → ℕ → Prop)
    [DecidableRel bad] (hn : ∀ i ∈ U, 0 ≤ b i)
    (charge : ∀ i ∈ U, ∃ d : ℕ → ℕ,
      Set.InjOn d (↑(U.filter (bad i)) : Set ℕ) ∧
      ∀ j ∈ U, bad i j → 24 < d j ∧ b j ≤ b i * ((3:ℝ)^7 / 2^(d j))) :
    (1 - (3:ℝ)^7 / 2^24) * (∑ i ∈ U, b i) ≤
      ∑ j ∈ U.filter (fun j => ¬ ∃ i ∈ U, bad i j), b j := by
  have hrow (i : ℕ) (hi : i ∈ U) :
      (∑ j ∈ U.filter (bad i), b j) ≤ toll 24 * b i := by
    obtain ⟨d,hd,hc⟩ := charge i hi
    refine row_bound _ b i (hn i hi) d hd ?_
    intro j hj
    obtain ⟨hj',hij⟩ := mem_filter.mp hj
    exact hc j hj' hij
  have hdis : (∑ j ∈ U.filter (fun j => ∃ i ∈ U, bad i j), b j) ≤
      toll 24 * ∑ i ∈ U, b i := by
    calc
      _ = ∑ j ∈ U, if ∃ i ∈ U, bad i j then b j else 0 := by rw [sum_filter]
      _ ≤ ∑ j ∈ U, ∑ i ∈ U, if bad i j then b j else 0 := by
        refine sum_le_sum ?_
        intro j hj
        have hnonneg (i : ℕ) (_ : i ∈ U) : 0 ≤ if bad i j then b j else 0 := by
          split_ifs
          · exact hn j hj
          · exact le_rfl
        by_cases h : ∃ i ∈ U, bad i j
        · rw [if_pos h]
          obtain ⟨i,hi,hij⟩ := h
          have hs := single_le_sum (f := fun k => if bad k j then b j else 0) hnonneg hi
          rwa [if_pos hij] at hs
        · rw [if_neg h]
          exact sum_nonneg hnonneg
      _ = ∑ i ∈ U, ∑ j ∈ U.filter (bad i), b j := by
        rw [sum_comm]
        simp only [sum_filter]
      _ ≤ ∑ i ∈ U, toll 24 * b i := sum_le_sum hrow
      _ = _ := by rw [mul_sum]
  have hsplit := sum_filter_add_sum_filter_not U (fun j => ∃ i ∈ U, bad i j) b
  rw [sub_mul, one_mul, sub_le_iff_le_add]
  calc
    _ = (∑ j ∈ U.filter (fun j => ¬ ∃ i ∈ U, bad i j), b j) +
        ∑ j ∈ U.filter (fun j => ∃ i ∈ U, bad i j), b j := by
      rw [add_comm]
      exact hsplit.symm
    _ ≤ _ := add_le_add le_rfl hdis

#print axioms prune_weight

end CollatzDeltaOne.Ridge
end
