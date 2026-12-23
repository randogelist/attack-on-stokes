import Mathlib

/-! Finite Bernstein tests for a real polynomial functional. The change of
variable is t = (1+x)/2. No positive representing measure is assumed. -/

set_option autoImplicit false
noncomputable section
namespace FRONTIER10B.C09
open Finset
open Polynomial (X)

abbrev Functional := Polynomial ℝ →ₗ[ℝ] ℝ

def coord : Polynomial ℝ := (2 : ℝ)⁻¹ • (1 + X)
def block (n k : ℕ) : Polynomial ℝ := coord ^ k * (1 - coord) ^ (n-k)
def bernstein (n k : ℕ) : Polynomial ℝ := n.choose k • block n k

def mass (L : Functional) (n k : ℕ) : ℝ := L (bernstein n k)
def deficit (L : Functional) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), max (-mass L n k) 0
def variation (L : Functional) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), |mass L n k|

theorem mass_eq (L : Functional) (n k : ℕ) :
    mass L n k = (n.choose k : ℝ) * L (block n k) := by
  unfold mass bernstein
  rw [map_nsmul, nsmul_eq_mul]

theorem total (L : Functional) (n : ℕ) :
    (∑ k ∈ range (n+1), mass L n k) = L 1 := by
  have h : (∑ k ∈ range (n+1), bernstein n k) = 1 := by
    calc
      _ = (coord + (1 - coord))^n := by
        rw [add_pow]
        refine sum_congr rfl ?_
        intro k _
        unfold bernstein block
        rw [nsmul_eq_mul] <;> ring
      _ = 1 := by rw [show coord + (1-coord) = 1 by ring, one_pow]
  unfold mass
  rw [← map_sum, h]

theorem variation_eq (L : Functional) (n : ℕ) :
    variation L n = L 1 + 2 * deficit L n := by
  unfold variation deficit
  rw [← total L n, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro k _
  rcases le_total (mass L n k) 0 with h|h
  · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h)]
    ring

private theorem split_block (n k : ℕ) (hk : k ≤ n) :
    block n k = block (n+1) k + block (n+1) (k+1) := by
  unfold block
  rw [show n+1-(k+1) = n-k by omega, show n+1-k = n-k+1 by omega,
      pow_succ (1-coord), pow_succ coord]
  ring

/-- Both summands on the right are evaluated on a single next-level
block each. The two contributions arriving at the same block have the
same sign, including when its value is zero. -/
theorem split_mass (L : Functional) (n k : ℕ) (hk : k ≤ n) :
    mass L n k =
      (n.choose k : ℝ) * L (block (n+1) k) +
      (n.choose k : ℝ) * L (block (n+1) (k+1)) := by
  rw [mass_eq, split_block n k hk, map_add, mul_add]

private theorem regroup (n : ℕ) (u : ℕ → ℝ) :
    (∑ k ∈ range (n+1), ((n.choose k : ℝ) * u k + (n.choose k : ℝ) * u (k+1))) =
    ∑ k ∈ range (n+2), ((n+1).choose k : ℝ) * u k := by
  let f (k : ℕ) := (n.choose k : ℝ) * u k
  have hf : (∑ k ∈ range (n+1), f k) =
      (∑ k ∈ range (n+1), f (k+1)) + u 0 := by
    have hz : f (n+1) = 0 := by simp [f, Nat.choose_eq_zero_of_lt]
    have h0 : f 0 = u 0 := by simp [f]
    have ht := sum_range_succ' f (n+1)
    rw [sum_range_succ f (n+1), hz, add_zero, h0] at ht
    exact ht
  rw [sum_add_distrib, sum_range_succ' (fun k => ((n+1).choose k : ℝ) * u k) (n+1)]
  unfold f at hf
  rw [hf, Nat.choose_zero_right, Nat.cast_one, one_mul, add_right_comm,
    ← sum_add_distrib]
  apply congrArg (fun x : ℝ => x + u 0)
  refine sum_congr rfl ?_
  intro k _
  rw [Nat.choose_succ_succ', Nat.cast_add]
  ring

theorem variation_step (L : Functional) (n : ℕ) : variation L n ≤ variation L (n+1) := by
  let u (k : ℕ) := |L (block (n+1) k)|
  calc
    variation L n ≤ ∑ k ∈ range (n+1),
        ((n.choose k : ℝ) * u k + (n.choose k : ℝ) * u (k+1)) := by
      unfold variation
      refine Finset.sum_le_sum ?_
      intro k hk
      rw [split_mass L n k (Nat.le_of_lt_succ (mem_range.mp hk))]
      refine (abs_add_le _ _).trans ?_
      simp [u, abs_mul]
    _ = _ := by
      rw [regroup]
      unfold variation
      refine sum_congr rfl ?_
      intro k _
      simp [mass_eq, u, abs_mul]

theorem deficit_mono (L : Functional) : Monotone (deficit L) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := variation_step L n
  rw [variation_eq, variation_eq] at h
  linarith

theorem deficit_nonneg (L : Functional) (n : ℕ) : 0 ≤ deficit L n :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem zero_iff (L : Functional) (n : ℕ) :
    deficit L n = 0 ↔ ∀ k ≤ n, 0 ≤ mass L n k := by
  constructor
  · intro h k hk
    have he : max (-mass L n k) 0 ≤ deficit L n :=
      Finset.single_le_sum (f := fun i => max (-mass L n i) 0)
        (fun _ _ => le_max_right _ _) (mem_range.mpr (by omega : k < n+1))
    have ht := (le_max_left _ _).trans he
    linarith
  · intro h
    unfold deficit
    apply Finset.sum_eq_zero
    intro k hk
    exact max_eq_right (neg_nonpos.mpr (h k (Nat.le_of_lt_succ (mem_range.mp hk))))

theorem all_levels_iff (L : Functional) :
    (∀ n k, k ≤ n → 0 ≤ mass L n k) ↔
      ∀ M, ∃ n ≥ M, deficit L n = 0 := by
  constructor
  · intro h M
    exact ⟨M, le_rfl, (zero_iff L M).mpr (h M)⟩
  · intro h n
    obtain ⟨m, hm, hz⟩ := h n
    exact (zero_iff L n).mp (le_antisymm ((deficit_mono L hm).trans hz.le)
      (deficit_nonneg L n))

private theorem error_le (n : ℕ) :
    1 / ((n : ℝ)+1)^2 ≤ 1 / ((n : ℝ)+1) := by
  have h : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  refine one_div_le_one_div_of_le (by positivity : 0 < (n : ℝ)+1) ?_
  nlinarith

/-- No asymptotic uniformity in the supply of the good levels is required.
The numerical enclosures are an explicit input. -/
theorem approx_iff (L : Functional) (est : ℕ → ℝ)
    (err : ∀ n, |est n - deficit L n| ≤ 1 / ((n : ℝ)+1)^2) :
    (∀ n k, k ≤ n → 0 ≤ mass L n k) ↔
      ∀ M, ∃ n ≥ M, est n ≤ 1 / ((n : ℝ)+1) := by
  constructor
  · intro h M
    refine ⟨M, le_rfl, ?_⟩
    have hv := (abs_le.mp (err M)).2
    rw [(zero_iff L M).mpr (h M), sub_zero] at hv
    exact hv.trans (error_le M)
  · intro h n
    apply (zero_iff L n).mp
    apply le_antisymm _ (deficit_nonneg L n)
    by_contra! hpos
    obtain ⟨M,hM⟩ := exists_nat_gt (2 / deficit L n)
    obtain ⟨l,hl,hest⟩ := h (max M n)
    have hm : M ≤ l := (le_max_left M n).trans hl
    have hm' : (M : ℝ) ≤ l := by exact_mod_cast hm
    have hn : n ≤ l := (le_max_right M n).trans hl
    have hlarge : 2 / deficit L n < (l : ℝ)+1 := by linarith
    have ht : 2 / ((l : ℝ)+1) < deficit L n := by
      apply (div_lt_iff₀ (by positivity : 0 < (l : ℝ)+1)).mpr
      rw [mul_comm]
      exact (div_lt_iff₀ hpos).mp hlarge
    rw [show (2 : ℝ) / ((l : ℝ)+1) =
        1 / ((l : ℝ)+1) + 1 / ((l : ℝ)+1) by ring] at ht
    have hv := (abs_le.mp (err l)).1
    linarith [deficit_mono L hn, error_le l]

end FRONTIER10B.C09
end
