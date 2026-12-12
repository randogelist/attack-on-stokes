import OddZeta.Uniform10r3.Spine.DistanceCross
import OddZeta.Uniform10r3.Spine.VonMangoldtKernel
import OddZeta.Uniform10r3.Spine.TwoMultiples
import OddZeta.Uniform10r3.Spine.DistanceRate

/-! Full residue classes are paired before using the product formula. -/
noncomputable section
namespace UniformOddZeta.Distance

def count (m c offset len : ℕ) : ℝ :=
  ∑ i ∈ Finset.range len, if (offset+i)%m = c then (1:ℝ) else 0

def correlation (A a b L N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 A, ArithmeticFunction.vonMangoldt m *
    ∑ c ∈ Finset.range m, count m c a L * count m c b N

private theorem residue_eq (i j m : ℕ) : i%m = j%m ↔ m ∣ Nat.dist i j := by
  rcases le_total i j with h|h
  · rw [show Nat.dist i j = j-i by unfold Nat.dist; omega]
    exact Nat.modEq_iff_dvd' h
  · rw [eq_comm, show Nat.dist i j = i-j by unfold Nat.dist; omega]
    exact Nat.modEq_iff_dvd' h


theorem pair_contraction (m a b L N : ℕ) (hm : 0 < m) :
    (∑ c ∈ Finset.range m, count m c a L * count m c b N) =
      ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range N,
        if m ∣ Nat.dist (a+i) (b+j) then (1:ℝ) else 0 := by
  unfold count
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single_of_mem ((a+i)%m) (Finset.mem_range.mpr (Nat.mod_lt _ hm))]
  · rw [if_pos rfl, one_mul, ← residue_eq, eq_comm ((b+j)%m)]
  · intro c _ hc
    rw [if_neg (Ne.symm hc), zero_mul]

theorem expand_correlation (A a b L N : ℕ) :
    correlation A a b L N = ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range N,
      kernel A (Nat.dist (a+i) (b+j)) := by
  unfold kernel correlation
  conv_rhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [pair_contraction m a b L N (Finset.mem_Icc.mp hm).1]
  simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]

theorem self_correlation (A a N : ℕ) :
    correlation A a a N N = triangle (kernel A) N := by
  rw [expand_correlation]
  unfold triangle
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Nat.dist (a+i) (a+j) = Nat.dist i j by unfold Nat.dist; omega]


def energy (A D L : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 A, ArithmeticFunction.vonMangoldt m *
    ∑ c ∈ Finset.range m, (count m c 0 (D+L+D) - x * count m c D L)^2

theorem energy_triangle (A D L : ℕ) (x : ℝ) :
    energy A D L x = triangle (kernel A) (D+L+D) + x^2 * triangle (kernel A) L -
      2*x * (triangle (kernel A) (D+L) - triangle (kernel A) D) := by
  have he : correlation A 0 D (D+L+D) L =
      triangle (kernel A) (D+L) - triangle (kernel A) D := by
    rw [expand_correlation]
    simpa only [zero_add] using distance_cross (kernel A) D L
  rw [← self_correlation A 0 (D+L+D), ← self_correlation A D L, ← he]
  unfold energy correlation
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

def reduced (A d : ℕ) : ℝ :=
  if d = 0 then 0 else
    Real.log d - ((if A < d then ArithmeticFunction.vonMangoldt d else 0) +
      (if 2*A < d ∧ 2 ∣ d then ArithmeticFunction.vonMangoldt (d/2) else 0))

theorem triangle_two (A N : ℕ) (h : N ≤ 3*A+1) :
    triangle (kernel A) N = (N:ℝ) * Chebyshev.psi A +
      2 * ∑ d ∈ Finset.range N, ((N:ℝ) - d) * reduced A d := by
  rw [triangle_expansion, kernel_zero]
  congr 2
  refine Finset.sum_congr rfl fun d hd => ?_
  by_cases hz : d = 0
  · simp [hz, reduced]
  have hu : d ≤ 3*A := by have := Finset.mem_range.mp hd; omega
  rw [if_neg hz, kernel_of_pos A d (Nat.pos_of_ne_zero hz), two_multiples _ A d hu,
    reduced, if_neg hz]

#print axioms UniformOddZeta.Distance.energy_triangle
#print axioms UniformOddZeta.Distance.triangle_two
end UniformOddZeta.Distance
