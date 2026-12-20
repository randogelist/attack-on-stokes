import FRONTIER_PRIME.Euler.RealGrowth
import FRONTIER_PRIME.Euler.RealAgreement
import FRONTIER_PRIME.Euler.SymmetricLaplace
import FRONTIER_PRIME.Euler.DyadicHadamard

/-! A real identity on x ≥ 2 implies the entire, symmetric product in E09.
No bounds for zeros or for a quotient are inputs to this implication. -/
namespace FrontierPrime.Expanded
open TheEndOfRH MeasureTheory
attribute [local instance] kFieldNumberField
set_option autoImplicit false

theorem E09_of_real_laplace {m n : ℕ} (F : DedekindContinuation (KField m n))
    (μ : Measure ℝ) (a : ℝ) (ha : 0 ≤ a)
    (ht : ∀ᵐ t : ℝ ∂μ, 0 ≤ t)
    (hi : ∀ x : ℝ, 2 ≤ x → Integrable (fun t : ℝ => Real.exp (x * t)) μ)
    (he : ∀ x : ℝ, 2 ≤ x → symLaplace μ a x =
      completed (rCount m n) (cCount m n) (logDiscK m n)
        (NumberField.dedekindZeta (KField m n)) x) :
    E09_HadamardProduct F := by
  obtain ⟨hd,hs,hb⟩ := symLaplace_spec μ a ha ht hi
  refine E09_of_entire_growth F hd (completion_of_real_agreement F hd he) hs ?_
  obtain ⟨A,hA,h⟩ :=
    real_growth (KField m n) (rCount m n) (cCount m n) (logDiscK m n)
  refine ⟨A,hA,?_⟩
  intro k z hz
  have hr : 4 ≤ (2 : ℝ)^(k+2) := by
    rw [pow_add]
    have ho : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
    linarith only [ho]
  refine (hb _ hr z (by rw [Metric.mem_sphere, dist_zero_right] at hz; exact hz.le)).trans ?_
  rw [he _ (le_add_of_nonneg_left (by positivity))]
  exact h k

end FrontierPrime.Expanded
