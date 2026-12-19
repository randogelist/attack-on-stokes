import OZDI_asym.DensityOne
import OZDI_asym.DensityOne.QuantDescent
import OZDI_asym.DensityOne.QuantCombination
import OZDI_asym.DensityOne.PrimeMinor
import OZDI_asym.DensityOne.PrimeMinorScale

/-!
# From a square matrix of ordinary prime coefficients to density one

This optional module uses the actual moving box in DensityOne.Statement.
It requires only a lower bound for a linear prime minor, before taking
products of jet coordinates. The determinant estimate is an explicit
hypothesis. There is no assumption about zeros or density.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open Filter

/-- Only the linear prime matrix enters. The indexing is arbitrary. -/
def PrimeMinorBound (i : ℕ) : Prop :=
  let t := shellDegree i
  ∃ p : ↥(grid t) → Nat.Primes, (∀ j, (p j).val ≤ (t + 2) ^ 6) ∧
    Real.exp (-((shellSize i : ℝ) ^ 4)) ≤ |(primeMinor t p).det|

def ShellPrimeControl (i : ℕ) : Prop :=
  PrimeControl (shellDegree i) ((shellDegree i + 2) ^ 6) (primeLoss (shellSize i))

theorem shell_control_of_minor (h : ∀ᶠ i : ℕ in atTop, PrimeMinorBound i) :
    ∀ᶠ i : ℕ in atTop, ShellPrimeControl i := by
  filter_upwards [h, prime_minor_scale] with i hi hcost
  obtain ⟨p, hp, hd⟩ := hi
  have hn := abs_pos.mp (lt_of_lt_of_le (Real.exp_pos _) hd)
  exact primeControl_of_minor p hp hn
    (hcost.trans (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le))

theorem detect_of_prime_control (h : ∀ᶠ i : ℕ in atTop, ShellPrimeControl i) :
    ∀ᶠ i : ℕ in atTop, Detect i := by
  filter_upwards [h, prime_scales, shellSize_tendsto.eventually_ge_atTop 1]
    with i hi scales hpos
  obtain ⟨hc, hs, ht, hg, hcols, hsize, hexp⟩ := scales
  let t := shellDegree i
  let s := shellSize i
  let q := (t + 2) ^ 6
  have hq : 1 ≤ q := one_le_pow₀ (by omega : 1 ≤ t + 2)
  have hpre : q ^ t ≤ s :=
    (pow_le_pow_right₀ hq (Nat.le_succ t)).trans hsize
  rintro w ⟨j, hj, hjw⟩
  let P := testOfRow t w
  let f (n : ℕ) := ‖coefficients P (n+1)‖
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (Finset.range s) f
    ⟨0, Finset.mem_range.mpr hpos⟩
  have he : 0 ≤ f n := norm_nonneg _
  have hprefix (m : ℕ) (hm : m ≤ q ^ t) : ‖coefficients P m‖ ≤ f n := by
    cases m with
    | zero => rw [ArithmeticFunction.map_zero, norm_zero]; exact he
    | succ k => exact hmax k (Finset.mem_range.mpr (hm.trans hpre))
  have hpc : PrimeControl t q (primeLoss s) := hi
  have hr := recover_prefix hpc hq hc hs ht hg hcols t le_rfl hpre
    P (row_grid t w) (row_degree t w) he hprefix (monoExp j)
  have hunit : ‖P.coeff (monoExp j)‖ = 1 := by
    unfold P
    rw [row_coeff t w j hj, hjw]
  have hbound : 1 ≤ f n * Real.exp (shellU (2 ^ i) s) :=
    hunit.ge.trans (hr.trans (mul_le_mul_of_nonneg_left hexp he))
  refine ⟨n, Finset.mem_range.mp hn, ?_⟩
  rw [← row_dirichlet]
  change Real.exp (-(shellU (2 ^ i) s)) ≤ f n
  rw [Real.exp_neg, ← one_div]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr hbound

end Secondgen.Admission.OZDIAsym.DensityOne

namespace Secondgen.Admission

open Filter OZDIAsym.DensityOne

theorem OZDI_Density_One_of_prime_control
    (h : ∀ᶠ i : ℕ in atTop, ShellPrimeControl i) : Statement :=
  OZDI_Density_One_of_detection (detect_of_prime_control h)

theorem OZDI_Density_One_of_prime_minor
    (h : ∀ᶠ i : ℕ in atTop, PrimeMinorBound i) : Statement :=
  OZDI_Density_One_of_prime_control (shell_control_of_minor h)

end Secondgen.Admission

end
