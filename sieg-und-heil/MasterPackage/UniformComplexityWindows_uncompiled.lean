import MasterPackage.UniformSingularSeriesFloor_uncompiled
import MasterPackage.AffineFiniteWindowError_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace MasterPackage.UniformComplexityWindows

open ChallengerDefinitions AffinePrimePowerNativeBoundV32
open AffinePrimePowerStrippingV31 AffineFiniteWindowError_uncompiled
open UniformSingularSeriesFloor

/-!
SOURCE ONLY — UNCOMPILED.
A uniform moving-system estimate, rather than a family of fixed-system
constants: order at most K and affine coefficient envelope at most X^(1/4)
give a common O(X^(3/4)) prime-power contamination estimate.
A uniform raw prefix correlation error O(X^theta), theta >= 3/4,
then gives genuine prime-pattern windows with a common power-width constant.
No correlation rate is claimed unconditionally. The coefficient range
is numerical, not an arbitrary Encodable task-index range.
-/

def BoundedComplexityAt (K : ℕ) (S : FiniteAffineSystem) (X : ℕ) : Prop :=
  S.forms.card ≤ K ∧ (affineEnvelopeCoefficient S : ℝ) ≤ (X : ℝ)^(1/4 : ℝ)

theorem boundedComplexity_mono (K : ℕ) (S : FiniteAffineSystem)
    (X Y : ℕ) (hXY : X ≤ Y) (h : BoundedComplexityAt K S X) :
    BoundedComplexityAt K S Y :=
  ⟨h.1,h.2.trans (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast hXY) (by norm_num))⟩

/-- Uniform in every affine system within the stated moving class. -/
theorem UNIFORM_MOVING_CONTAMINATION_POWER_BOUND (K : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ∀ S : FiniteAffineSystem, S.PositiveSlopes →
        BoundedComplexityAt K S X →
        affinePrimePowerContamination S 1 X ≤ D*(X : ℝ)^(3/4 : ℝ) := by
  obtain ⟨C,hC,hNative⟩ := EXISTS_NATIVE_CONTAMINATION_ENVELOPE
  have hLog : ∀ᶠ y : ℝ in atTop, 1 ≤ Real.log y :=
    (tendsto_atTop.1 Real.tendsto_log_atTop) 1
  have hSmall : ∀ᶠ y : ℝ in atTop,
      ‖Real.log y ^ (K : ℝ)‖ ≤ (1 : ℝ)*‖y^(1/10 : ℝ)‖ :=
    (Real.isLittleO_log_rpow_rpow_atTop (s := (1/10 : ℝ)) (K : ℝ)
      (by norm_num)).bound zero_lt_one
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hLog.and hSmall)
  obtain ⟨N,hN⟩ := exists_nat_ge R
  let D : ℝ := (K : ℝ)*C*(2 : ℝ)^(3/5 : ℝ)
  refine ⟨D,by dsimp [D]; positivity,max N 1,?_⟩
  intro X hX S hSlopes hComp
  let y : ℝ := (affineEnvelope S X : ℝ)
  let A : ℝ := affineEnvelopeCoefficient S
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast affineEnvelopeCoefficient_pos S
  have hA0 : 0 ≤ A := by linarith
  have hyEq : y = A*((X : ℝ)+1) := by
    dsimp [y,A,affineEnvelope]
    push_cast <;> rfl
  have hXY : (X : ℝ) ≤ y := by
    rw [hyEq]
    nlinarith only [mul_nonneg (show 0 ≤ A-1 by linarith) hx.le, hA1]
  have hy : 0 < y := hx.trans_le hXY
  have hRy : R ≤ y := hN.trans
    ((by exact_mod_cast (show N ≤ X from (le_max_left _ _).trans hX) :
      (N : ℝ) ≤ X).trans hXY)
  have hh := hR y hRy
  have hLog1 : 1 ≤ Real.log y := hh.1
  have hLog0 : 0 ≤ Real.log y := by linarith
  have hLogPow : Real.log y^K ≤ y^(1/10 : ℝ) := by
    have hs := hh.2
    rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hLog0 _),
      abs_of_nonneg (Real.rpow_nonneg hy.le _), one_mul] at hs
    exact hs
  have hk : S.forms.card-1 ≤ K := (Nat.sub_le _ _).trans hComp.1
  have hPow : Real.log y^(S.forms.card-1) ≤ y^(1/10 : ℝ) :=
    (pow_le_pow_right₀ hLog1 hk).trans hLogPow
  have hKr : (S.forms.card : ℝ) ≤ K := by exact_mod_cast hComp.1
  have hCoef : A ≤ (X : ℝ)^(1/4 : ℝ) := hComp.2
  have hyUpper : y ≤ 2*(X : ℝ)^(5/4 : ℝ) := by
    calc
      y = A*((X : ℝ)+1) := hyEq
      _ ≤ (X : ℝ)^(1/4 : ℝ)*(2*(X : ℝ)) :=
        mul_le_mul hCoef (by linarith) (by linarith) (Real.rpow_nonneg hx.le _)
      _ = 2*((X : ℝ)^(1/4 : ℝ)*(X : ℝ)^(1 : ℝ)) := by
        rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
  have hYPower : y^(3/5 : ℝ) ≤ (2 : ℝ)^(3/5 : ℝ)*(X : ℝ)^(3/4 : ℝ) := by
    calc
      _ ≤ (2*(X : ℝ)^(5/4 : ℝ))^(3/5 : ℝ) :=
        Real.rpow_le_rpow hy.le hyUpper (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
          (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
        norm_num
  calc
    affinePrimePowerContamination S 1 X ≤ contaminationEnvelope S C X :=
      hNative S X hSlopes
    _ = Real.log y^(S.forms.card-1)*((S.forms.card : ℝ)*(C*Real.sqrt y)) := rfl
    _ ≤ y^(1/10 : ℝ)*((K : ℝ)*(C*Real.sqrt y)) := by
      exact mul_le_mul hPow
        (mul_le_mul_of_nonneg_right hKr (mul_nonneg hC.le (Real.sqrt_nonneg _)))
        (by positivity) (Real.rpow_nonneg hy.le _)
    _ = ((K : ℝ)*C)*y^(3/5 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have he : y^(1/10 : ℝ)*y^(1/2 : ℝ) = y^(3/5 : ℝ) := by
        rw [← Real.rpow_add hy]; norm_num
      rw [← he]
      ring
    _ ≤ ((K : ℝ)*C)*((2 : ℝ)^(3/5 : ℝ)*(X : ℝ)^(3/4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hYPower (by positivity)
    _ = D*(X : ℝ)^(3/4 : ℝ) := by dsimp [D]; ring

/-- Independent genuinely uniform raw correlation rate premise. -/
def UniformComplexityPrefixRate (K : ℕ) (θ : ℝ) : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ S : FiniteAffineSystem, S.Eligible → BoundedComplexityAt K S X →
      affinePrefixError S S.singularSeries X ≤ E*(X : ℝ)^θ

/-- One common late-window threshold and width constant for the entire
moving bounded-complexity class. Both native contamination and the
singular-series lower bound are uniform in that class. -/
theorem UNIFORM_COMPLEXITY_RATE_TO_WINDOWS
    (K : ℕ) (θ : ℝ) (hθ : (3/4 : ℝ) ≤ θ)
    (hRate : UniformComplexityPrefixRate K θ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∃ N : ℕ, ∀ X Y : ℕ, N ≤ X →
      X < Y → Y ≤ 2*X →
      H*(X : ℝ)^θ < (Y : ℝ)-(X : ℝ) →
      ∀ S : FiniteAffineSystem, S.Eligible → BoundedComplexityAt K S X →
        ∃ n : ℕ, X < n ∧ n ≤ Y ∧ S.PrimePatternAt n := by
  obtain ⟨E,hE,N,hN⟩ := hRate
  obtain ⟨D,hD,J,hJ⟩ := UNIFORM_MOVING_CONTAMINATION_POWER_BOUND K
  let c := singularFloor K
  have hc : 0 < c := SINGULAR_FLOOR_POS K
  let H := (E+(E+D)*(2 : ℝ)^θ)/c
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨H,hH,max (max N J) 1,?_⟩
  intro X Y hX hXY hY2 hWidth S he hComp
  have hNX : N ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hJX : J ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hy1 : (1 : ℝ) ≤ Y := by exact_mod_cast (hX1.trans hXY.le)
  have hYr : (Y : ℝ) ≤ 2*(X : ℝ) := by exact_mod_cast hY2
  have hx0 : 0 ≤ (X : ℝ) := by positivity
  have hCompY := boundedComplexity_mono K S X Y hXY.le hComp
  have hPX := hN X hNX S he hComp
  have hPY := hN Y (hNX.trans hXY.le) S he hCompY
  have hCont := hJ Y (hJX.trans hXY.le) S he.2.1 hCompY
  have hCont' : affinePrimePowerContamination S 1 Y ≤ D*(Y : ℝ)^θ :=
    hCont.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy1 hθ) hD)
  have hYpow : (Y : ℝ)^θ ≤ (2 : ℝ)^θ*(X : ℝ)^θ := by
    calc
      _ ≤ (2*(X : ℝ))^θ :=
        Real.rpow_le_rpow (by positivity) hYr (by linarith)
      _ = _ := Real.mul_rpow (by norm_num) hx0
  have hBudget : affinePrefixError S S.singularSeries X +
      affinePrefixError S S.singularSeries Y +
      affinePrimePowerContamination S 1 Y ≤
      (E+(E+D)*(2 : ℝ)^θ)*(X : ℝ)^θ := by
    calc
      _ ≤ E*(X : ℝ)^θ + (E+D)*(Y : ℝ)^θ := by
        nlinarith only [hPX,hPY,hCont']
      _ ≤ E*(X : ℝ)^θ + (E+D)*((2 : ℝ)^θ*(X : ℝ)^θ) :=
        add_le_add_left (mul_le_mul_of_nonneg_left hYpow (add_nonneg hE hD)) _
      _ = _ := by ring
  have hScale : c*H = E+(E+D)*(2 : ℝ)^θ := by
    dsimp [H]
    field_simp [hc.ne'] <;> ring
  have hw := mul_lt_mul_of_pos_left hWidth hc
  rw [← mul_assoc,hScale] at hw
  have hFloor : c ≤ S.singularSeries :=
    UNIFORM_SINGULAR_SERIES_FLOOR K S he hComp.1
  have hLen : 0 ≤ (Y : ℝ)-(X : ℝ) := by
    exact sub_nonneg.mpr (by exact_mod_cast hXY.le)
  exact FINITE_WINDOW_HIT_OF_ERROR_BUDGET S S.singularSeries X Y hXY.le
    (hBudget.trans_lt (hw.trans_le (mul_le_mul_of_nonneg_right hFloor hLen)))

#print axioms UNIFORM_MOVING_CONTAMINATION_POWER_BOUND
#print axioms UNIFORM_COMPLEXITY_RATE_TO_WINDOWS

end MasterPackage.UniformComplexityWindows
