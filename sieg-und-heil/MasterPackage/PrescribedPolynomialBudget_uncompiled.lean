import MasterPackage.MovingAffineGapMaster_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.PrescribedPolynomialBudget

open SlowUniformDiagonal MovingAffineGapMaster
open ChallengerDefinitions AffineCorrelationSectorGPRib

/-!
SOURCE ONLY — UNCOMPILED.
A supplied uniform power rate with polynomial dependence on the task
index admits the explicit budget floor(X^beta) for beta*(p+2)<q.
A separate counterexample proves that pointwise convergence alone
cannot imply a prescribed unbounded budget. The rate premise here is
on the entire movingMasterError when that family is selected; it is
not derived from RH or from a rate on raw correlations alone.
-/

def polynomialBudget (β : ℝ) (X : ℕ) : ℕ :=
  ⌊(X : ℝ)^β⌋₊

theorem polynomialBudget_mono (β : ℝ) (hβ : 0 ≤ β) :
    Monotone (polynomialBudget β) := by
  intro X Y hXY
  apply Nat.floor_mono
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hXY) hβ

theorem polynomialBudget_le_self (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (X : ℕ) : polynomialBudget β X ≤ X := by
  by_cases h : X = 0
  · subst X
    simp [polynomialBudget, Real.zero_rpow hβ.ne']
  · have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    unfold polynomialBudget
    apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le hx hβ1).trans_eq (Real.rpow_one _)

theorem polynomialBudget_cofinal (β : ℝ) (hβ : 0 < β) :
    Tendsto (polynomialBudget β) atTop atTop := by
  have hPow : Tendsto (fun X : ℕ => (X : ℝ)^β) atTop atTop :=
    (Real.tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop.2
  intro m
  by_cases hm : m = 0
  · exact Filter.Eventually.of_forall (fun X => by simp [hm])
  · filter_upwards [(tendsto_atTop.1 hPow) (m : ℝ)] with X hX
    exact (Nat.le_floor_iff' hm).mpr hX

def PolynomialErrorRate (E : ℕ → ℕ → ℝ) (C : ℝ) (p : ℕ) (q : ℝ) : Prop :=
  ∃ N : ℕ, ∀ Y : ℕ, N ≤ Y → ∀ i : ℕ,
    |E i Y| ≤ C*((i : ℝ)+1)^p/(Y : ℝ)^q

/-- Finite budget inequality, valid for any prescribed nondecreasing or
otherwise chosen budget; monotonicity is not needed at this step. -/
theorem error_le_stage_of_budget_inequality
    (E : ℕ → ℕ → ℝ) (C : ℝ) (p : ℕ) (q : ℝ)
    (hC : 0 ≤ C) (hq : 0 ≤ q)
    (X Y b i : ℕ) (hX : 1 ≤ X) (hXY : X ≤ Y) (hi : i ≤ b)
    (hRate : |E i Y| ≤ C*((i : ℝ)+1)^p/(Y : ℝ)^q)
    (hBudget : C*((b : ℝ)+1)^(p+2) ≤ (X : ℝ)^q) :
    |E i Y| ≤ stageError b := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hy : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hYpow : (X : ℝ)^q ≤ (Y : ℝ)^q :=
    Real.rpow_le_rpow hx.le (by exact_mod_cast hXY) hq
  have hib : (i : ℝ)+1 ≤ (b : ℝ)+1 := by
    have hh : (i : ℝ) ≤ b := by exact_mod_cast hi
    linarith
  have hnum := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ (i : ℝ)+1) hib p) hC
  have hRate' : |E i Y| ≤ C*((b : ℝ)+1)^p/(Y : ℝ)^q :=
    hRate.trans (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hy.le _))
  have hb : 0 < ((b : ℝ)+1)^2 := by positivity
  have hyq := Real.rpow_pos_of_pos hy q
  have hBudget' : (C*((b : ℝ)+1)^p)*((b : ℝ)+1)^2 ≤ (Y : ℝ)^q := by
    calc
      _ = C*((b : ℝ)+1)^(p+2) := by rw [pow_add]; ring
      _ ≤ _ := hBudget.trans hYpow
  unfold stageError
  apply hRate'.trans
  exact (div_le_div_iff₀ hyq hb).mpr (by simpa using hBudget')

/-- Power-rate assumption gives an explicit growing polynomial task range. -/
theorem POLYNOMIAL_RATE_TO_PRESCRIBED_BUDGET
    (E : ℕ → ℕ → ℝ) (C q β : ℝ) (p : ℕ)
    (hC : 0 ≤ C) (hq : 0 < q) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hExponent : β*((p : ℝ)+2) < q)
    (hRate : PolynomialErrorRate E C p q) :
    SlowUniform E (polynomialBudget β) := by
  obtain ⟨N,hN⟩ := hRate
  let δ : ℝ := q-β*((p : ℝ)+2)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hPow : Tendsto (fun X : ℕ => (X : ℝ)^δ) atTop atTop :=
    (Real.tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  refine ⟨polynomialBudget_mono β hβ.le, polynomialBudget_cofinal β hβ,
    polynomialBudget_le_self β hβ hβ1, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 1),
    (tendsto_atTop.1 hPow) (C*(2 : ℝ)^(p+2))] with X hX hAbsorb
  intro Y hXY i hi
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hB : (polynomialBudget β X : ℝ) ≤ (X : ℝ)^β :=
    Nat.floor_le (Real.rpow_nonneg hx.le _)
  have hPow1 : 1 ≤ (X : ℝ)^β := by
    calc
      1 = (X : ℝ)^(0 : ℝ) := by simp
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 hβ.le
  have hB2 : (polynomialBudget β X : ℝ)+1 ≤ 2*(X : ℝ)^β := by linarith
  have hBudget : C*((polynomialBudget β X : ℝ)+1)^(p+2) ≤ (X : ℝ)^q := by
    calc
      _ ≤ C*(2*(X : ℝ)^β)^(p+2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB2 _) hC
      _ = (C*(2 : ℝ)^(p+2))*(X : ℝ)^(β*((p : ℝ)+2)) := by
        rw [mul_pow, ← Real.rpow_natCast ((X : ℝ)^β) (p+2), ← Real.rpow_mul hx.le]
        push_cast
        ring
      _ ≤ (X : ℝ)^δ * (X : ℝ)^(β*((p : ℝ)+2)) :=
        mul_le_mul_of_nonneg_right hAbsorb (Real.rpow_nonneg hx.le _)
      _ = _ := by
        rw [← Real.rpow_add hx]
        congr 1
        dsimp [δ]
        ring
  exact error_le_stage_of_budget_inequality E C p q hC hq.le
    X Y (polynomialBudget β X) i hX1 hXY hi
    (hN Y (((le_max_left _ _).trans hX).trans hXY) i) hBudget

/-- Direct master specialization. Its full-error rate includes the
consecutive-gap counts, not merely the raw affine correlation. -/
theorem POLYNOMIAL_MASTER_RATE_TO_EXPLICIT_BUDGET
    (C q β : ℝ) (p : ℕ)
    (hC : 0 ≤ C) (hq : 0 < q) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hExponent : β*((p : ℝ)+2) < q)
    (hRate : PolynomialErrorRate movingMasterError C p q) :
    SlowUniform movingMasterError (polynomialBudget β) ∧
      AffineNormalizedCorrelationSector := by
  have h := POLYNOMIAL_RATE_TO_PRESCRIBED_BUDGET movingMasterError C q β p
    hC hq hβ hβ1 hExponent hRate
  exact ⟨h, AFFINE_CORRELATION_IFF_MOVING_MASTER.mpr ⟨_,h⟩⟩

/-- The diagonal spike moves with any predetermined cofinal budget.
Every fixed coordinate eventually vanishes, but the currently admitted
last coordinate has error one. -/
def movingSpike (B : ℕ → ℕ) (i X : ℕ) : ℝ :=
  if i = B X then 1 else 0

theorem movingSpike_pointwise_zero (B : ℕ → ℕ)
    (hB : Tendsto B atTop atTop) (i : ℕ) :
    Tendsto (movingSpike B i) atTop (𝓝 (0 : ℝ)) := by
  apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
  filter_upwards [(tendsto_atTop.1 hB) (i+1)] with X hX
  have hne : i ≠ B X := by omega
  simp [movingSpike,hne]

theorem NO_PREDETERMINED_BUDGET_FROM_POINTWISE
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) :
    ∃ E : ℕ → ℕ → ℝ,
      (∀ i : ℕ, Tendsto (E i) atTop (𝓝 (0 : ℝ))) ∧
      ¬ SlowUniform E B := by
  refine ⟨movingSpike B,movingSpike_pointwise_zero B hB,?_⟩
  intro h
  obtain ⟨N,hN⟩ := eventually_atTop.1 h.2.2.2
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((tendsto_atTop.1 hB) 1)
  let X := max N M
  have hp := hM X (le_max_right _ _)
  have he := hN X (le_max_left _ _) X le_rfl (B X) le_rfl
  have hh : (1 : ℝ) ≤ stageError (B X) := by simpa [movingSpike] using he
  unfold stageError at hh
  have hz : (1 : ℝ) ≤ B X := by exact_mod_cast hp
  have hlt : 1/((B X : ℝ)+1)^2 < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < ((B X : ℝ)+1)^2)).mpr
    nlinarith
  exact (not_le_of_gt hlt) hh

#print axioms POLYNOMIAL_RATE_TO_PRESCRIBED_BUDGET
#print axioms POLYNOMIAL_MASTER_RATE_TO_EXPLICIT_BUDGET
#print axioms NO_PREDETERMINED_BUDGET_FROM_POINTWISE

end MasterPackage.PrescribedPolynomialBudget
