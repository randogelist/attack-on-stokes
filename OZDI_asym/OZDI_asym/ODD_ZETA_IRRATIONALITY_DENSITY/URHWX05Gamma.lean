import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Control
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-!
# WX-05. A uniform estimate for a shifted real-place gamma factor

Bound the complex integral by its real counterpart. Shift the real
argument once to reach the interval of monotonicity and round up to
a factorial. The imaginary part of the shift is unrestricted.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter MeasureTheory
open scoped Topology

theorem gamma_integral_bound {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, Real.Gamma_eq_integral hz]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards with x hx
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]

theorem gamma_real_bound {x : ℝ} (hx : 1 ≤ x) :
    Real.Gamma x ≤ (⌈x⌉₊ : ℝ) ^ ⌈x⌉₊ := by
  have hp : 0 < x := by linarith
  have hn := Nat.le_ceil x
  calc
    Real.Gamma x ≤ x * Real.Gamma x :=
      le_mul_of_one_le_left (Real.Gamma_pos_of_pos hp).le hx
    _ = Real.Gamma (x + 1) := (Real.Gamma_add_one hp.ne').symm
    _ ≤ Real.Gamma ((⌈x⌉₊ : ℝ) + 1) :=
      Real.Gamma_strictMonoOn_Ici.monotoneOn
        (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    _ = (Nat.factorial ⌈x⌉₊ : ℝ) := Real.Gamma_nat_eq_factorial _
    _ ≤ _ := by exact_mod_cast Nat.factorial_le_pow ⌈x⌉₊

theorem gammaR_bound {z : ℂ} (hz : 2 ≤ z.re) :
    ‖Complex.Gammaℝ z‖ ≤ (⌈z.re / 2⌉₊ : ℝ) ^ ⌈z.re / 2⌉₊ := by
  have hp : 0 < (z / 2).re := by rw [Complex.div_ofNat_re]; linarith
  have hu : ‖(Real.pi : ℂ) ^ (-z / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      Complex.div_ofNat_re, Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
  rw [Complex.Gammaℝ_def, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hu).trans ((gamma_integral_bound hp).trans ?_)
  rw [Complex.div_ofNat_re]
  exact gamma_real_bound (by linarith)

theorem power_control {s : ℂ} {n : ℕ} {A : ℝ} (hs : 2 ≤ s.re) (ha : 1 ≤ A)
    (hn : 0 < (n : ℝ)) (hu : (n : ℝ) ≤ A * s.re) :
    (n : ℝ) ^ n ≤ Real.exp (A^2 * s.re * Real.log ‖s + 2‖) := by
  have hr := outer_re hs
  have hl := outer_log hs
  have hp : 0 ≤ A := by linarith
  have hb := scaled_log (by linarith [hr.2]) hl ha hn
    (hu.trans (mul_le_mul_of_nonneg_left hr.1 hp))
  calc
    (n : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log n) := by
      rw [Real.exp_nat_mul, Real.exp_log hn]
    _ ≤ Real.exp (A * s.re * (A * Real.log ‖s + 2‖)) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hb hn.le).trans
        (mul_le_mul_of_nonneg_right hu (mul_nonneg hp (by linarith))))
    _ = _ := by ring_nf

theorem Controlled.gammaR (μ : ℂ) (hμ : 0 ≤ μ.re) :
    Controlled (fun s => Complex.Gammaℝ (s + μ)) := by
  refine ⟨(1 + μ.re)^2, sq_nonneg _, fun s hs => ?_⟩
  have hz : 2 ≤ (s + μ).re := by rw [Complex.add_re]; linarith
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (s + μ).re / 2 by linarith)
  refine (gammaR_bound hz).trans (power_control hs (show 1 ≤ 1 + μ.re by linarith) ?_ ?_)
  · linarith [Nat.le_ceil ((s + μ).re / 2)]
  · rw [Complex.add_re] at hceil ⊢
    nlinarith

end Secondgen.Admission.OddURH.WX05

end
