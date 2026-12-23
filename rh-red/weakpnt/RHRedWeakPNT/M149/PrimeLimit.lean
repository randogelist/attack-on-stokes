import KTheta6N.Spine.PNTA_Consequences
import RHRed.GIGAGP.M149Proof.FromTheta
import Statements

/-!
The AP prime number theorem for ordinary primes supplies the qualitative
asymptotic. The rate needed for the zero criterion comes from the M149 tests.
-/
set_option autoImplicit false

namespace GPArithmetic.M149
open Finset Filter Asymptotics NativePrimeProbe

theorem theta_lower : ThetaLower := by
  intro q hq c hc
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have he : (fun x : ℝ => classTheta q x) ~[atTop]
      (fun x : ℝ => x / (q.totient : ℝ)) := by
    have H := chebyshev_asymptotic_pnt (q := q) (a := 1)
      (by omega) (Nat.coprime_one_left _) (by omega)
    have heq : (fun x : ℝ => classTheta q x) =
        (fun x : ℝ => ∑ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime,
          if p % q = 1 then Real.log p else 0) := by
      funext x
      have hi : Icc 0 ⌊x⌋₊ = Iic ⌊x⌋₊ := by ext; simp
      rw [classTheta, hi, sum_filter]
      apply sum_congr rfl
      intro i _
      simp only [primeWeight, Nat.mod_eq_of_lt (by omega : 1 < q), ite_and]
    rw [heq]
    exact H
  have hlim : Tendsto (fun x : ℝ => classTheta q x / (x / (q.totient : ℝ)))
      atTop (nhds 1) := by
    apply (isEquivalent_iff_tendsto_one ?_).mp he
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (div_pos hx hφ).ne'
  have hb : c * (q.totient : ℝ) < 1 := (lt_div_iff₀ hφ).mp hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (hlim.eventually (lt_mem_nhds hb)), eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  have h := (lt_div_iff₀ (div_pos hn' hφ)).mp hn
  calc
    c * (n : ℝ) = c * q.totient * ((n : ℝ) / q.totient) := by field_simp
    _ ≤ _ := h.le

/-- The arithmetic condition forces the usual open-strip Dirichlet GRH. -/
theorem dirichlet_of_allGIGA (h : AllGIGA) : DirichletLZerosOnLine := by
  have hz := dirichlet_of_comparisons_theta (comparisons_iff_allGIGA.mpr h) theta_lower
  intro q _ χ s h0 h1 he
  exact hz q χ s ⟨he, h0, h1⟩

theorem dirichlet_of_search_nonhalt (h : ¬ SearchHalts) : DirichletLZerosOnLine :=
  dirichlet_of_allGIGA (search_nonhalt_iff_allGIGA.mp h)

#print axioms dirichlet_of_allGIGA
#print axioms dirichlet_of_search_nonhalt
end GPArithmetic.M149
