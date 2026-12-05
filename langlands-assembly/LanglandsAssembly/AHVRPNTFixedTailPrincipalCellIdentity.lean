import LanglandsAssembly.AHVRPNTFixedTailArithmeticIdentity

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace LanglandsAssembly
namespace AHVRPNTFixedTailPrincipalCellIdentity

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailBanachAbel
open AHVRPNTFixedTailArithmeticIdentity

/-!
# Principal cell kernel for the AHVRPNT fixed-tail route

The only correction left by the exact arithmetic increment identity occurs for
the principal character.  On the positive unit cell [N,N+1], its discrepancy
factors into

  u^(-1/2-it) * (u^(-b) - (N+1)^(-b)).

Consequently its norm is the purely real kernel

  u^(-1/2) * |u^(-b) - (N+1)^(-b)|.

This module proves that exact reduction.  It does not yet bound the real
r-power difference; that is the next one-variable estimate.
-/

/-- Horizontal cpow factorization on the positive real axis. -/
theorem cpow_point_factor
    (u b t : ℝ) (hu : 0 < u) :
    (u : ℂ) ^ (-(point b t)) =
      ((u ^ (-b) : ℝ) : ℂ) *
        (u : ℂ) ^ (-(criticalPoint t)) := by
  rw [point_eq_criticalPoint_add]
  have hneg :
      -(criticalPoint t + (b : ℂ)) =
        ((-b : ℝ) : ℂ) + (-(criticalPoint t)) := by
    apply Complex.ext <;> simp
  rw [hneg, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne')]
  rw [← Complex.ofReal_cpow hu.le (-b)]

/-- The critical-line oscillatory factor has norm u^(-1/2), independently of
the height t. -/
theorem norm_cpow_neg_criticalPoint
    (u t : ℝ) (hu : 0 < u) :
    ‖(u : ℂ) ^ (-(criticalPoint t))‖ =
      u ^ (-(1 / 2 : ℝ)) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp [criticalPoint]

/-- Pointwise complex kernel after extracting the endpoint weight. -/
def principalCellKernel
    (b t : ℝ) (N : ℕ) (u : ℝ) : ℂ :=
  (u : ℂ) ^ (-(criticalPoint t)) *
    (((u ^ (-b) -
      Real.rpow ((N + 1 : ℕ) : ℝ) (-b)) : ℝ) : ℂ)

/-- The difference of the two complex powers is exactly the principal-cell
kernel. -/
theorem principalCellKernel_eq
    (b t : ℝ) (N : ℕ) (u : ℝ) (hu : 0 < u) :
    (u : ℂ) ^ (-(point b t)) -
        (powerWeight b N : ℂ) *
          (u : ℂ) ^ (-(criticalPoint t)) =
      principalCellKernel b t N u := by
  rw [cpow_point_factor u b t hu]
  unfold principalCellKernel powerWeight
  simp only [Complex.ofReal_sub, Complex.ofReal_natCast]
  ring

/-- On the positive axis the kernel norm is completely real. -/
theorem norm_principalCellKernel
    (b t : ℝ) (N : ℕ) (u : ℝ) (hu : 0 < u) :
    ‖principalCellKernel b t N u‖ =
      u ^ (-(1 / 2 : ℝ)) *
        |u ^ (-b) - Real.rpow ((N + 1 : ℕ) : ℝ) (-b)| := by
  unfold principalCellKernel
  rw [norm_mul, norm_cpow_neg_criticalPoint u t hu,
    Complex.norm_real, Real.norm_eq_abs]

/-- Both complex power factors are interval integrable on a positive unit cell. -/
theorem cellPower_intervalIntegrable
    (N : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s))
      volume (N : ℝ) ((N + 1 : ℕ) : ℝ) := by
  apply intervalIntegral.intervalIntegrable_cpow
  right
  have hNN : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by norm_num
  rw [Set.uIcc_of_le hNN]
  have hN0 : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  simp [hN0.ne']

/-- The principal cell error is the interval integral of the factored kernel. -/
theorem principalCellError_eq_integral_kernel
    (b t : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    principalCellError b t N =
      ∫ u in (N : ℝ)..((N + 1 : ℕ) : ℝ),
        principalCellKernel b t N u := by
  have hp :
      IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-(point b t)))
        volume (N : ℝ) ((N + 1 : ℕ) : ℝ) :=
    cellPower_intervalIntegrable N hN (point b t)
  have hc :
      IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-(criticalPoint t)))
        volume (N : ℝ) ((N + 1 : ℕ) : ℝ) :=
    cellPower_intervalIntegrable N hN (criticalPoint t)
  have hw :
      IntervalIntegrable
        (fun u : ℝ =>
          (powerWeight b N : ℂ) *
            (u : ℂ) ^ (-(criticalPoint t)))
        volume (N : ℝ) ((N + 1 : ℕ) : ℝ) :=
    hc.const_mul _
  unfold principalCellError
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hp hw]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (by norm_num :
    (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ))] at hu
  have hN0 : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  exact principalCellKernel_eq b t N u (hN0.trans_le hu.1)

/-- The complex cell error is dominated by the real kernel norm integral. -/
theorem norm_principalCellError_le_real_kernel
    (b t : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ‖principalCellError b t N‖ ≤
      ∫ u in (N : ℝ)..((N + 1 : ℕ) : ℝ),
        u ^ (-(1 / 2 : ℝ)) *
          |u ^ (-b) - Real.rpow ((N + 1 : ℕ) : ℝ) (-b)| := by
  rw [principalCellError_eq_integral_kernel b t N hN]
  have hNN : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by norm_num
  calc
    ‖∫ u in (N : ℝ)..((N + 1 : ℕ) : ℝ),
        principalCellKernel b t N u‖
        ≤ ∫ u in (N : ℝ)..((N + 1 : ℕ) : ℝ),
            ‖principalCellKernel b t N u‖ :=
      intervalIntegral.norm_integral_le_integral_norm hNN
    _ = ∫ u in (N : ℝ)..((N + 1 : ℕ) : ℝ),
        u ^ (-(1 / 2 : ℝ)) *
          |u ^ (-b) - Real.rpow ((N + 1 : ℕ) : ℝ) (-b)| := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hNN] at hu
      have hN0 : (0 : ℝ) < (N : ℝ) := by
        exact_mod_cast (show 0 < N by omega)
      exact norm_principalCellKernel b t N u (hN0.trans_le hu.1)

end AHVRPNTFixedTailPrincipalCellIdentity
end LanglandsAssembly
