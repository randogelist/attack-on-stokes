import OZDI_asym.DensityOne.Assemble
import OZDI_asym.DensityOne.DegreeBound
import OZDI_asym.DensityOne.ShellLoss
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Detection of a unit column weight

Use the weights as coefficients of a complex polynomial on the common
monomial family. If the entire arithmetic prefix were below the detection
threshold, degree descent would force every weight to have norm below one.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open Filter

private def weightedTest (t : ℕ) (w : ℕ → ℂ) : Test :=
  ∑ e ∈ colExps t, w (Encodable.encode e) • colTest e

private theorem weighted_coeff (t : ℕ) (w : ℕ → ℂ) (e : Index →₀ ℕ) :
    (weightedTest t w).coeff e =
      if e ∈ colExps t then w (Encodable.encode e) else 0 := by
  simp only [weightedTest, MvPolynomial.coeff_sum, colTest, MvPolynomial.smul_monomial,
    smul_eq_mul, mul_one, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']

private theorem weighted_support (t : ℕ) (w : ℕ → ℂ) :
    (weightedTest t w).support ⊆ colExps t := by
  intro e he
  by_contra hn
  exact MvPolynomial.mem_support_iff.mp he (by rw [weighted_coeff, if_neg hn])

private theorem weighted_vars (t : ℕ) (w : ℕ → ℂ) :
    (weightedTest t w).vars ⊆ grid t := by
  intro j hj
  obtain ⟨e, he, hje⟩ := (MvPolynomial.mem_vars_iff_mem_support j).mp hj
  obtain ⟨h₁, h₂⟩ := (colExps_bounds (weighted_support t w he)).1 j hje
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h₁),
    Finset.mem_range.mpr (Nat.lt_succ_of_le h₂)⟩

private theorem weighted_degree (t : ℕ) (w : ℕ → ℂ) :
    (weightedTest t w).totalDegree ≤ t := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_le fun e he => (colExps_bounds (weighted_support t w he)).2

private theorem weighted_dirichlet (t : ℕ) (w : ℕ → ℂ) (n : ℕ) :
    coefficients (weightedTest t w) (n + 1) =
      ∑ j ∈ monoCols t, w j * coefficients (monoBasis j) (n + 1) := by
  have hinj : Function.Injective (Encodable.encode : (Index →₀ ℕ) → ℕ) :=
    Encodable.encode_injective
  rw [coefficients_colExps (weighted_support t w) n, monoCols, Finset.sum_image hinj.injOn]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [weighted_coeff, if_pos he, monoBasis, monoExp_encode]

theorem detect_of_prime_bound
    (h : ∀ᶠ i : ℕ in atTop, PrimeBound (shellDegree i) ((shellDegree i + 2) ^ 6)
      (inverseBudget (shellSize i))) :
    ∀ᶠ i : ℕ in atTop, Detect i := by
  filter_upwards [h, shell_losses] with i hp hloss
  obtain ⟨hB, hg, hs, hj, hsize, hcount, hm, hstrict⟩ := hloss
  let t := shellDegree i
  let s := shellSize i
  let δ := Real.exp (-shellU (2 ^ i) s)
  have hd : 0 ≤ δ := (Real.exp_pos _).le
  have hL : 1 ≤ (t + 2) ^ 6 := one_le_pow₀ (by omega : 1 ≤ t + 2)
  intro w hu
  obtain ⟨j, hjm, hunit⟩ := hu
  rw [monoCols] at hjm
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hjm
  have heq : ‖(weightedTest t w).coeff e‖ = 1 := by
    rw [weighted_coeff, if_pos he]
    exact hunit
  by_contra hn
  have hv : ∀ n ≤ ((t + 2) ^ 6) ^ t, ‖coefficients (weightedTest t w) n‖ ≤ δ := by
    intro n hlen
    cases n with
    | zero =>
      rw [ArithmeticFunction.map_zero, norm_zero]
      exact hd
    | succ n =>
      rw [weighted_dirichlet]
      exact (lt_of_not_ge (fun hlarge => hn ⟨n, hlen.trans hsize, hlarge⟩)).le
  have hb := degree_bound hB hg hs hj hp hL hsize hcount hm hd
    (weightedTest t w) (weighted_vars t w) (weighted_degree t w) le_rfl hv e
  exact (not_le_of_gt hstrict) (heq.ge.trans hb)

end Secondgen.Admission.OZDIAsym.DensityOne

end
