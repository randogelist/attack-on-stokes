import Mathlib

/-! Weighted multiples beyond the cutoff, expressed by Chebyshev partial sums. -/
noncomputable section
namespace UniformOddZeta.Distance

def tail (A k N : ℕ) : ℝ :=
  ∑ d ∈ Finset.range N, ((N : ℝ) - d) *
    (if k * A < d ∧ k ∣ d then ArithmeticFunction.vonMangoldt (d / k) else 0)

private theorem sum_prefixes (N : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ Finset.range N, ((N : ℝ) - d) * f d) =
      ∑ x ∈ Finset.range N, ∑ d ∈ Finset.range (x + 1), f d := by
  calc
    _ = ∑ d ∈ Finset.range N, ∑ x ∈ Finset.range N, if d ≤ x then f d else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have he : (Finset.range N).filter (fun x => d ≤ x) = Finset.Ico d N := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
      have h : (∑ _x ∈ (Finset.range N).filter (fun x => d ≤ x), f d) =
          ((N : ℝ) - d) * f d := by
        rw [he, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico,
          Nat.cast_sub (Finset.mem_range.mp hd).le]
      simpa only [Finset.sum_filter] using h.symm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      have he : (Finset.range N).filter (fun d => d ≤ x) = Finset.range (x + 1) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      simpa only [Finset.sum_filter] using
        congrArg (fun s : Finset ℕ => ∑ d ∈ s, f d) he

private theorem multiples_prefix (A k x : ℕ) (hk : 0 < k) :
    (∑ d ∈ Finset.range (x + 1),
      if k * A < d ∧ k ∣ d then ArithmeticFunction.vonMangoldt (d / k) else 0) =
    ∑ m ∈ Finset.Ioc A (x / k), ArithmeticFunction.vonMangoldt m := by
  have hdiv (m : ℕ) : m ≤ x / k ↔ k * m ≤ x := by
    rw [Nat.le_div_iff_mul_le hk, Nat.mul_comm m k]
  let s := (Finset.range (x + 1)).filter (fun d => k * A < d ∧ k ∣ d)
  have hsum : (∑ m ∈ Finset.Ioc A (x / k), ArithmeticFunction.vonMangoldt m) =
      ∑ d ∈ s, ArithmeticFunction.vonMangoldt (d / k) := by
    refine Finset.sum_bij (fun m _ => k * m) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hm
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hdiv m).mp hu)),
          Nat.mul_lt_mul_of_pos_left hl hk, ⟨m, rfl⟩⟩
    · intro i _ j _ he
      exact mul_left_cancel₀ hk.ne' he
    · intro d hd
      obtain ⟨hr, hl, hv⟩ := Finset.mem_filter.mp hd
      obtain ⟨m, rfl⟩ := hv
      have hgt : A < m := by
        by_contra! h
        exact (not_le_of_gt hl) (Nat.mul_le_mul_left k h)
      have hle : k * m ≤ x := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      exact ⟨m, Finset.mem_Ioc.mpr ⟨hgt, (hdiv m).mpr hle⟩, rfl⟩
    · intro m _
      rw [Nat.mul_div_cancel_left m hk]
  simpa only [s, Finset.sum_filter] using hsum.symm

theorem tail_eq (A k N : ℕ) (hk : 0 < k) :
    tail A k N = ∑ x ∈ Finset.range N,
      (if k * A ≤ x then Chebyshev.psi (↑(x / k : ℕ)) - Chebyshev.psi A else 0) := by
  unfold tail
  rw [sum_prefixes]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [multiples_prefix A k x hk]
  have hdiv : A ≤ x / k ↔ k * A ≤ x := by
    rw [Nat.le_div_iff_mul_le hk, Nat.mul_comm A k]
  by_cases hx : k * A ≤ x
  · have ha := hdiv.mpr hx
    have hu : Finset.Ioc 0 A ∪ Finset.Ioc A (x / k) = Finset.Ioc 0 (x / k) := by
      ext m
      simp only [Finset.mem_union, Finset.mem_Ioc]
      omega
    have hd : Disjoint (Finset.Ioc 0 A) (Finset.Ioc A (x / k)) := by
      apply Finset.disjoint_left.mpr
      intro m hl hr
      exact (not_lt.mpr (Finset.mem_Ioc.mp hl).2) (Finset.mem_Ioc.mp hr).1
    simp only [if_pos hx, Chebyshev.psi, Nat.floor_natCast]
    rw [← hu, Finset.sum_union hd, add_sub_cancel_left]
  · have ha : x / k < A := lt_of_not_ge (fun h => hx (hdiv.mp h))
    rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro m hm
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hm
    exact (lt_irrefl A (hl.trans (hu.trans_lt ha))).elim

end UniformOddZeta.Distance
