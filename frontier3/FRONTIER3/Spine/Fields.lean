import FRONTIER3.Spine.Prefix

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace FRONTIER3

/-! Optional all-field specialization. The rational data are an enumeration of
    polynomial functions (on integers) and their tensor pole orders.
    Correct enumeration and the analytic estimates are external obligations. -/

def rootNumber (f : ℤ → ℤ) (p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun x => f (x : ℤ) % (p : ℤ) = 0)).card

def tensorRow (f : ℤ → ℤ) (m : ℕ) : ℚ :=
  ∑ p ∈ primes m, (rootNumber f p : ℚ)^2

def fieldScore (f : ℕ → ℤ → ℤ) (r : ℕ → ℕ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc 1 n,
    energy (coeff (tensorRow (f i)) (r i : ℚ)) n / (2 : ℚ)^i


/-- Only the root counts at primes through 4^N matter to this row. -/
theorem tensor_cells {f g : ℤ → ℤ} {N : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ≤ 4^N → rootNumber f p = rootNumber g p) :
    CellMatch (tensorRow f) (tensorRow g) N := by
  have he (j : ℕ) (hj : j ≤ 2^N) : tensorRow f j = tensorRow g j := by
    unfold tensorRow
    refine Finset.sum_congr rfl ?_
    intro p hp
    obtain ⟨hr, hprime⟩ := Finset.mem_filter.mp hp
    rw [h p hprime ((Finset.mem_Icc.mp hr).2.trans (square_cutoff hj))]
  intro m _ hm
  rw [he m hm, he (m-1) ((Nat.sub_le m 1).trans hm)]

theorem fieldScore_prefix {f g : ℕ → ℤ → ℤ} {r s : ℕ → ℕ} {N : ℕ}
    (count : ∀ i ∈ Finset.Icc 1 N, ∀ p : ℕ, p.Prime → p ≤ 4^N →
      rootNumber (f i) p = rootNumber (g i) p)
    (rank : ∀ i ∈ Finset.Icc 1 N, r i = s i)
    (n : ℕ) (hn : n ≤ N) : fieldScore f r n = fieldScore g s n := by
  unfold fieldScore
  refine Finset.sum_congr rfl ?_
  intro i hi
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
  have hiN : i ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨h1,h2.trans hn⟩
  have he := energy_of_cells (r i : ℚ) (tensor_cells (count i hiN)) hn
  rw [he, rank i hiN]

end FRONTIER3
end
