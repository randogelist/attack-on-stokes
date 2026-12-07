import OddZetaConditional.Zeta3Native.BeukersCutout
import OddZetaConditional.Zeta3Native.IntegerForms
import OddZetaConditional.Zeta3Native.LCMArithmetic
import OddZetaConditional.Zeta3Native.StrongPNTEnvelope
import OddZetaConditional.Zeta3Native.AHVREnvelope
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Native reassembly of the retained Beukers proof

The only analytic providers in this parameterized module are explicit theorem
arguments. In particular there is no irrationality, LCM-growth, or small-form
axiom. The original source package remains separately preserved.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace Zeta3Native

/-- Literal Chebyshev-psi contract of the recovered StrongPNT donor. -/
def StrongPNTInput : Prop :=
  ∃ c : ℝ, 0 < c ∧
    Asymptotics.IsBigO atTop
      (fun x : ℝ => Chebyshev.psi x - x)
      (fun x : ℝ =>
        x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2)))

/-- The narrow arithmetic edge consumed by the original irrationality tail. -/
def EventualDenominatorBound : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (denominator n : ℝ) ^ 3 ≤ (21 : ℝ) ^ n

/-- The same denominator-cleared form as the original `fun1`. -/
def clearedForm (n : ℕ) : ℝ :=
  (denominator n : ℝ) ^ 3 * beukersIntegral n

/-- There is room between the natural exponential LCM rate and base 21. -/
theorem one_lt_log_twentyone_div_three :
    1 < Real.log (21 : ℝ) / 3 := by
  have hpow : (Real.exp 1) ^ 3 < (21 : ℝ) := by
    have hstep : (Real.exp 1) ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9
        (by positivity) (by simp)
    exact hstep.trans (by norm_num)
  have hexp : Real.exp (3 : ℝ) < (21 : ℝ) := by
    simpa only [Real.exp_one_pow, Nat.cast_ofNat] using hpow
  have hlog : (3 : ℝ) < Real.log (21 : ℝ) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 hexp
  linarith

/-- A real eventual psi budget is transported to natural LCM cutoffs. -/
theorem denominatorBound_of_eventual_psi_budget
    (hpsi : ∀ᶠ x : ℝ in atTop,
      Chebyshev.psi x ≤ (Real.log (21 : ℝ) / 3) * x) :
    EventualDenominatorBound := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hnat : ∀ᶠ n : ℕ in atTop,
      Chebyshev.psi (n : ℝ) ≤
        (Real.log (21 : ℝ) / 3) * (n : ℝ) :=
    hcast.eventually hpsi
  simpa only [EventualDenominatorBound, denominator, Nat.lcmUpto] using
    eventually_lcmUpto_cube_le_twentyone_pow_of_psi_le hnat

/-- StrongPNT is spent directly on the denominator edge, with no pi(x) detour. -/
theorem denominatorBound_of_strongPNT (hPNT : StrongPNTInput) :
    EventualDenominatorBound := by
  have hε : 0 < Real.log (21 : ℝ) / 3 - 1 := by
    linarith [one_lt_log_twentyone_div_three]
  have hlinear := eventually_psi_le_linear_of_literatureHypothesis
    hPNT (Real.log (21 : ℝ) / 3 - 1) hε
  apply denominatorBound_of_eventual_psi_budget
  filter_upwards [hlinear] with x hx
  calc
    Chebyshev.psi x ≤ (1 + (Real.log (21 : ℝ) / 3 - 1)) * x := hx
    _ = (Real.log (21 : ℝ) / 3) * x := by ring

/-- Full-AHVR's principal square-root error output supplies the same edge.
The weak sharp critical-line counting statistic is not substituted for it. -/
theorem denominatorBound_of_principalAHVR (hAHVR : PrincipalSquareRootBound) :
    EventualDenominatorBound := by
  have hε : 0 < Real.log (21 : ℝ) / 3 - 1 := by
    linarith [one_lt_log_twentyone_div_three]
  have hlinear := eventually_psi_le_linear_of_principalSquareRootBound
    hAHVR (Real.log (21 : ℝ) / 3 - 1) hε
  apply denominatorBound_of_eventual_psi_budget
  filter_upwards [hlinear] with x hx
  calc
    Chebyshev.psi x ≤ (1 + (Real.log (21 : ℝ) / 3 - 1)) * x := hx
    _ = (Real.log (21 : ℝ) / 3) * x := by ring

theorem clearedForm_pos (hB : RetainedBeukersEndpoints) (n : ℕ) :
    0 < clearedForm n := by
  have hd : 0 < (denominator n : ℝ) := by
    exact_mod_cast (Nat.lcmUpto_pos n)
  exact mul_pos (pow_pos hd 3) (hB.positive n)

/-- Exact integer-linear-form transport from the retained integrality theorem. -/
theorem clearedForm_integer_linear (hB : RetainedBeukersEndpoints) (n : ℕ) :
    ∃ A B : ℤ, clearedForm n = (A : ℝ) * zetaThree + (B : ℝ) :=
  hB.cleared_integer_linear_form n

/-- Reassemble the original 21/24 contraction from the two independent edges. -/
theorem clearedForm_eventually_geometric
    (hB : RetainedBeukersEndpoints) (hD : EventualDenominatorBound) :
    ∀ᶠ n : ℕ in atTop,
      clearedForm n ≤ (2 * zetaThree) * (7 / 8 : ℝ) ^ n := by
  filter_upwards [hD] with n hn
  calc
    clearedForm n = (denominator n : ℝ) ^ 3 * beukersIntegral n := rfl
    _ ≤ (21 : ℝ) ^ n * beukersIntegral n :=
      mul_le_mul_of_nonneg_right hn (hB.positive n).le
    _ ≤ (21 : ℝ) ^ n * ((2 * zetaThree) * (1 / 24 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left (hB.upper_bound_normalized n)
        (pow_nonneg (by norm_num) n)
    _ = (2 * zetaThree) * ((21 : ℝ) ^ n * (1 / 24 : ℝ) ^ n) := by ring
    _ = (2 * zetaThree) * ((21 : ℝ) * (1 / 24 : ℝ)) ^ n := by rw [mul_pow]
    _ = (2 * zetaThree) * (7 / 8 : ℝ) ^ n := by norm_num

/-- Receiving theorem for any native provider of the exact denominator edge. -/
theorem irrational_of_beukers_and_denominator
    (hB : RetainedBeukersEndpoints) (hD : EventualDenominatorBound) :
    Irrational zetaThree := by
  exact irrational_of_eventually_geometric_integer_forms
    zetaThree clearedForm (2 * zetaThree) (7 / 8 : ℝ)
    (by norm_num) (by norm_num)
    (clearedForm_pos hB) (clearedForm_integer_linear hB)
    (clearedForm_eventually_geometric hB hD)

/-- Parameterized native formal closure using the recovered StrongPNT edge. -/
theorem irrational_of_beukers_and_strongPNT
    (hB : RetainedBeukersEndpoints) (hPNT : StrongPNTInput) :
    Irrational zetaThree :=
  irrational_of_beukers_and_denominator hB (denominatorBound_of_strongPNT hPNT)

/-- The native AHVR route uses the identical retained Beukers receiver. -/
theorem irrational_of_beukers_and_principalAHVR
    (hB : RetainedBeukersEndpoints) (hAHVR : PrincipalSquareRootBound) :
    Irrational zetaThree :=
  irrational_of_beukers_and_denominator hB (denominatorBound_of_principalAHVR hAHVR)

/-- The endpoint is the actual Mathlib Riemann-zeta value at three. -/
theorem riemannZeta_three_realpart_irrational_of_beukers_and_strongPNT
    (hB : RetainedBeukersEndpoints) (hPNT : StrongPNTInput) :
    Irrational (riemannZeta (3 : ℂ)).re := by
  rw [riemannZeta_three_re_eq]
  exact irrational_of_beukers_and_strongPNT hB hPNT

/-- Complex rational exclusion, matching the original upstream endpoint. -/
theorem riemannZeta_three_no_rational_of_beukers_and_strongPNT
    (hB : RetainedBeukersEndpoints) (hPNT : StrongPNTInput) :
    ¬ ∃ q : ℚ, (q : ℂ) = riemannZeta (3 : ℂ) := by
  rintro ⟨q, hq⟩
  apply irrational_of_beukers_and_strongPNT hB hPNT
  refine ⟨q, ?_⟩
  have hreal := congrArg Complex.re hq
  simpa [riemannZeta_three_eq] using hreal

end Zeta3Native
