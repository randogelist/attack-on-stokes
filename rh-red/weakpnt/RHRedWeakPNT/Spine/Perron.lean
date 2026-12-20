import RHRedWeakPNT.Spine.Defs
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.TruncatedPerronPsi

/-! Isolate the integral estimate from the uniform truncation error.
The height has one extra log power compared with the paper estimate so
we can absorb the absolute Perron constant before summing characters. -/

noncomputable section
namespace RHRedWeakPNT
open Filter Complex DirichletCharacter MeasureTheory

/-- The normalized main integral in the project's truncated Perron theorem. -/
def perronMain {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x T : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t in (-T)..T,
    -(deriv (LFunction χ) ((1 + 1 / Real.log x : ℝ) + t * I) /
        LFunction χ ((1 + 1 / Real.log x : ℝ) + t * I)) *
      (x : ℂ) ^ (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I) /
        ((1 + 1 / Real.log x : ℝ) + t * I)

/-- Only characters whose square is nonprincipal require cancellation. -/
def PerronSaving : Prop :=
  ∀ A D : ℕ, ∀ᶠ x : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    (q : ℝ) ≤ Real.log x ^ A → χ ^ 2 ≠ 1 →
      ‖perronMain χ x (Real.log x ^ (D + 4))‖ ≤ x / Real.log x ^ (D + 1)

/-- Both truncation terms cost at most x / L^(D+1) at the selected height.
The leftover logarithm absorbs both terms and the main integral. -/
private theorem truncation_budget {x L C : ℝ} (D : ℕ) (hx : 0 < x)
    (hL : 1 ≤ L) (hC : 0 < C) (hCL : 2 * C + 1 ≤ L) (hT : L ^ (D + 4) ≤ x) :
    C * (x * L ^ 2 / L ^ (D + 4) + L) + x / L ^ (D + 1) ≤ x / L ^ D := by
  have hL0 := zero_lt_one.trans_le hL
  have h₁ : x * L ^ 2 / L ^ (D + 4) ≤ x / L ^ (D + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show 2 + (D + 1) ≤ D + 4 by omega)) hx.le
  have h₂ : L ≤ x / L ^ (D + 1) := by
    rw [le_div_iff₀ (by positivity), ← pow_succ']
    exact (pow_le_pow_right₀ hL (show D + 1 + 1 ≤ D + 4 by omega)).trans hT
  calc
    _ ≤ C * (x / L ^ (D + 1) + x / L ^ (D + 1)) + x / L ^ (D + 1) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC.le) le_rfl
    _ = (2 * C + 1) * (x / L ^ (D + 1)) := by ring
    _ ≤ L * (x / L ^ (D + 1)) := mul_le_mul_of_nonneg_right hCL (by positivity)
    _ = x / L ^ D := by rw [pow_succ]; field_simp

theorem twisted_of_perron (h : PerronSaving) : TwistedSaving := by
  obtain ⟨C, hC, hP⟩ := GlobalTheory.PerronPsi.truncated_perron_psi
  intro A D
  have hsmall : ∀ᶠ x : ℝ in atTop, Real.log x ^ (D + 4) ≤ x := by
    have ht := (isLittleO_log_rpow_rpow_atTop ((D + 4 : ℕ) : ℝ)
      (show (0 : ℝ) < 1 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [ht, eventually_ge_atTop (1 : ℝ)] with x he hx
    simpa only [Real.rpow_natCast, Real.rpow_one, one_mul,
      Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx) (D + 4)),
      Real.norm_of_nonneg (zero_le_one.trans hx)] using he
  filter_upwards [h A D, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 * C + 1)),
    hsmall] with x hint hx hL hCL hr
  intro q hq χ hqA hχ
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by linarith
  let T := Real.log x ^ (D + 4)
  have hT : T ≤ x := hr
  have hT2 : 2 ≤ T := by
    refine hL.trans ?_
    simpa only [pow_one] using
      (pow_le_pow_right₀ hL1 (show 1 ≤ D + 4 by omega))
  have herr : ‖twist χ x - perronMain χ x T‖ ≤ C * (x * Real.log x ^ 2 / T + Real.log x) :=
    hP q χ x T hT2 (by linarith) hx
  calc
    ‖twist χ x‖ = ‖twist χ x - perronMain χ x T + perronMain χ x T‖ := by rw [sub_add_cancel]
    _ ≤ ‖twist χ x - perronMain χ x T‖ + ‖perronMain χ x T‖ := norm_add_le _ _
    _ ≤ C * (x * Real.log x ^ 2 / T + Real.log x) + x / Real.log x ^ (D + 1) :=
      add_le_add herr (hint q χ hqA hχ)
    _ ≤ x / Real.log x ^ D := truncation_budget D hx0 hL1 hC hCL hT

end RHRedWeakPNT
