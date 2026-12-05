import LanglandsAssembly.AHVRPNTFixedTailPrincipalCellIdentity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace LanglandsAssembly
namespace AHVRPNTFixedTailPrincipalCellBound

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailPrincipalCellIdentity

/-!
# Quantitative principal-cell bound

For b >= 0 and N >= 1, the endpoint weight x^(-b) varies by at most

  b * N^(-b-1)

across [N,N+1].  Multiplication by the critical-line factor contributes
N^(-1/2), giving the summable cell bound

  ||principalCellError b t N|| <= b * N^(-b-3/2).

The proof uses only the real mean-value theorem and the exact kernel
factorization from the preceding module.
-/

/-- Negative powers decrease on a positive unit cell. -/
theorem rpow_cell_difference_nonneg
    (b : ℝ) (hb : 0 ≤ b)
    (N : ℕ) (hN : 1 ≤ N)
    (u : ℝ)
    (hu : u ∈ Set.Icc (N : ℝ) ((N + 1 : ℕ) : ℝ)) :
    0 ≤ u ^ (-b) -
      Real.rpow ((N + 1 : ℕ) : ℝ) (-b) := by
  have hu0 : 0 < u := by
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (show 0 < N by omega)
    exact hN0.trans_le hu.1
  exact sub_nonneg.mpr
    (Real.rpow_le_rpow_of_nonpos hu0 hu.2 (neg_nonpos.mpr hb))

/-- Mean-value estimate supplying the extra inverse-power factor. -/
theorem rpow_cell_difference_le
    (b : ℝ) (hb : 0 ≤ b)
    (N : ℕ) (hN : 1 ≤ N)
    (u : ℝ)
    (hu : u ∈ Set.Icc (N : ℝ) ((N + 1 : ℕ) : ℝ)) :
    u ^ (-b) -
        Real.rpow ((N + 1 : ℕ) : ℝ) (-b) ≤
      b * Real.rpow (N : ℝ) (-b - 1) := by
  let v : ℝ := ((N + 1 : ℕ) : ℝ)
  have hN0 : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  have hu0 : 0 < u := hN0.trans_le hu.1
  have huv : u ≤ v := by simpa [v] using hu.2
  by_cases heq : u = v
  · subst u
    simp only [sub_self]
    exact mul_nonneg hb (Real.rpow_nonneg hN0.le _)
  have huvlt : u < v := lt_of_le_of_ne huv heq
  let f : ℝ → ℝ := fun x => x ^ (-b)
  let f' : ℝ → ℝ := fun x => (-b) * x ^ (-b - 1)
  have hcont : ContinuousOn f (Set.Icc u v) := by
    intro x hx
    have hx0 : 0 < x := hu0.trans_le hx.1
    exact
      (Real.hasDerivAt_rpow_const (p := -b)
        (Or.inl hx0.ne')).continuousAt.continuousWithinAt
  have hderiv :
      ∀ x ∈ Set.Ioo u v, HasDerivAt f (f' x) x := by
    intro x hx
    have hx0 : 0 < x := hu0.trans hx.1
    exact Real.hasDerivAt_rpow_const (p := -b) (Or.inl hx0.ne')
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope
      (f := f) (f' := f') huvlt hcont hderiv
  dsimp [f, f'] at hslope
  have hden : v - u ≠ 0 := sub_ne_zero.mpr huvlt.ne'
  have hmul :
      ((-b) * c ^ (-b - 1)) * (v - u) =
        v ^ (-b) - u ^ (-b) :=
    (eq_div_iff hden).mp hslope
  have hdiff :
      u ^ (-b) - v ^ (-b) =
        b * c ^ (-b - 1) * (v - u) := by
    calc
      u ^ (-b) - v ^ (-b) =
          -(v ^ (-b) - u ^ (-b)) := by ring
      _ = -(((-b) * c ^ (-b - 1)) * (v - u)) := by rw [← hmul]
      _ = b * c ^ (-b - 1) * (v - u) := by ring
  have hNc : (N : ℝ) ≤ c := by
    exact hu.1.trans hc.1.le
  have hexp : -b - 1 ≤ 0 := by linarith
  have hpow :
      c ^ (-b - 1) ≤ (N : ℝ) ^ (-b - 1) :=
    Real.rpow_le_rpow_of_nonpos hN0 hNc hexp
  have hlen0 : 0 ≤ v - u := sub_nonneg.mpr huv
  have hlen1 : v - u ≤ 1 := by
    dsimp [v]
    norm_num at hu ⊢
    linarith [hu.1]
  calc
    u ^ (-b) - Real.rpow ((N + 1 : ℕ) : ℝ) (-b)
        = b * c ^ (-b - 1) * (v - u) := by
            simpa [v] using hdiff
    _ ≤ b * (N : ℝ) ^ (-b - 1) * (v - u) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hb) hlen0
    _ ≤ b * (N : ℝ) ^ (-b - 1) * 1 := by
      exact mul_le_mul_of_nonneg_left hlen1
        (mul_nonneg hb (Real.rpow_nonneg hN0.le _))
    _ = b * Real.rpow (N : ℝ) (-b - 1) := by ring

/-- Pointwise real kernel bound on the positive unit cell. -/
theorem real_principal_kernel_le
    (b : ℝ) (hb : 0 ≤ b)
    (N : ℕ) (hN : 1 ≤ N)
    (u : ℝ)
    (hu : u ∈ Set.Icc (N : ℝ) ((N + 1 : ℕ) : ℝ)) :
    u ^ (-(1 / 2 : ℝ)) *
        |u ^ (-b) - Real.rpow ((N + 1 : ℕ) : ℝ) (-b)| ≤
      b * Real.rpow (N : ℝ) (-b - (3 / 2 : ℝ)) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  have hu0 : 0 < u := hN0.trans_le hu.1
  have hdiff0 :=
    rpow_cell_difference_nonneg b hb N hN u hu
  have hdiff :=
    rpow_cell_difference_le b hb N hN u hu
  rw [abs_of_nonneg hdiff0]
  have hhalf :
      u ^ (-(1 / 2 : ℝ)) ≤
        (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hN0 hu.1 (by norm_num)
  calc
    u ^ (-(1 / 2 : ℝ)) *
        (u ^ (-b) - Real.rpow ((N + 1 : ℕ) : ℝ) (-b))
        ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) *
            (b * (N : ℝ) ^ (-b - 1)) := by
          exact mul_le_mul hhalf hdiff
            (rpow_cell_difference_nonneg b hb N hN u hu)
            (Real.rpow_nonneg hu0.le _)
    _ = b *
        ((N : ℝ) ^ (-(1 / 2 : ℝ)) *
          (N : ℝ) ^ (-b - 1)) := by ring
    _ = b * (N : ℝ) ^
        ((-(1 / 2 : ℝ)) + (-b - 1)) := by
          rw [Real.rpow_add hN0]
    _ = b * Real.rpow (N : ℝ) (-b - (3 / 2 : ℝ)) := by
          congr 2
          ring

/-- Uniform-in-height principal-cell error bound. -/
theorem PRINCIPAL_CELL_ERROR_BOUND
    (b : ℝ) (hb : 0 ≤ b)
    (t : ℝ)
    (N : ℕ) (hN : 1 ≤ N) :
    ‖principalCellError b t N‖ ≤
      b * Real.rpow (N : ℝ) (-b - (3 / 2 : ℝ)) := by
  rw [principalCellError_eq_integral_kernel b t N hN]
  have hNN : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by norm_num
  have hbound :
      ∀ u ∈ Set.uIoc (N : ℝ) ((N + 1 : ℕ) : ℝ),
        ‖principalCellKernel b t N u‖ ≤
          b * Real.rpow (N : ℝ) (-b - (3 / 2 : ℝ)) := by
    intro u hu
    rw [Set.uIoc_of_le hNN] at hu
    have hIcc :
        u ∈ Set.Icc (N : ℝ) ((N + 1 : ℕ) : ℝ) :=
      ⟨hu.1.le, hu.2⟩
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (show 0 < N by omega)
    rw [norm_principalCellKernel b t N u
      (hN0.trans_lt hu.1)]
    exact real_principal_kernel_le b hb N hN u hIcc
  have h :=
    intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa only [Nat.cast_add, Nat.cast_one, sub_self, abs_one, mul_one]
    using h

end AHVRPNTFixedTailPrincipalCellBound
end LanglandsAssembly
