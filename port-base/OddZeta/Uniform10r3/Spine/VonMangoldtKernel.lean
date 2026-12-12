import Mathlib

/-! The truncated von Mangoldt divisor sum for positive and zero distances. -/
noncomputable section
namespace UniformOddZeta.Distance

def kernel (A d : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 A, if m ∣ d then (ArithmeticFunction.vonMangoldt m : ℝ) else 0

theorem kernel_of_pos (A d : ℕ) (hd : 0 < d) :
    kernel A d = Real.log d -
      ∑ m ∈ Finset.Ioc A d, (if m ∣ d then ArithmeticFunction.vonMangoldt m else 0) := by
  let lo := (Finset.Icc 1 A).filter (fun m => m ∣ d)
  let hi := (Finset.Ioc A d).filter (fun m => m ∣ d)
  have hdis : Disjoint lo hi := by
    apply Finset.disjoint_left.mpr
    intro m hl hh
    have h₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).2
    have h₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hh).1).1
    exact (not_lt.mpr h₁) h₂
  have hu : lo ∪ hi = d.divisors := by
    ext m
    simp only [lo, hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro (⟨_, hm⟩ | ⟨_, hm⟩) <;> exact Nat.mem_divisors.mpr ⟨hm, hd.ne'⟩
    · intro hm
      have hv := Nat.dvd_of_mem_divisors hm
      rcases le_or_gt m A with hl | hh
      · exact Or.inl ⟨⟨Nat.pos_of_mem_divisors hm, hl⟩, hv⟩
      · exact Or.inr ⟨⟨hh, Nat.le_of_dvd hd hv⟩, hv⟩
  have hs : (∑ m ∈ lo, ArithmeticFunction.vonMangoldt m) +
      (∑ m ∈ hi, ArithmeticFunction.vonMangoldt m) = Real.log d := by
    rw [← Finset.sum_union hdis, hu, ArithmeticFunction.vonMangoldt_sum]
  apply eq_sub_iff_add_eq.mpr
  simpa only [lo, hi, Finset.sum_filter, kernel] using hs

theorem kernel_zero (A : ℕ) : kernel A 0 = Chebyshev.psi A := by
  have hi : Finset.Icc 1 A = Finset.Ioc 0 A := by
    ext m
    rw [Finset.mem_Icc, Finset.mem_Ioc] <;> omega
  simp only [kernel, dvd_zero, if_true, hi, Chebyshev.psi, Nat.floor_natCast]

end UniformOddZeta.Distance
