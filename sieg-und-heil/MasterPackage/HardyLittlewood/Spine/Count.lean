import MasterPackage.LogWeightRemoval_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.HardyLittlewood

open ChallengerDefinitions AffinePrimePowerNativeBoundV32 LogWeightRemoval

/-- Count starting points in [1,X]. The largest prime may exceed X. -/
def primeTupleCount (H : ShiftPattern) (X : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 X).filter (fun n => ∀ h ∈ H.shifts, (n + h).Prime)).card

theorem primeTupleCount_eq (H : ShiftPattern) (X : ℕ) :
    primeTupleCount H X = supportCount H.toAffineSystem.PrimePatternAt 1 X := by
  classical
  unfold primeTupleCount supportCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro n _
  constructor
  · intro hp L hL
    change L ∈ H.shifts.image (fun h => (⟨1, h⟩ : AffineForm)) at hL
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hL
    simpa only [AffineForm.eval, one_mul] using hp h hh
  · intro hp h hh
    have hL : (⟨1, h⟩ : AffineForm) ∈ H.toAffineSystem.forms := by
      change (⟨1, h⟩ : AffineForm) ∈ H.shifts.image (fun t => (⟨1, t⟩ : AffineForm))
      exact Finset.mem_image.mpr ⟨h, hh, rfl⟩
    simpa only [AffineForm.eval, one_mul] using hp ⟨1, h⟩ hL

theorem forms_card (H : ShiftPattern) :
    H.toAffineSystem.forms.card = H.shifts.card := by
  change (H.shifts.image (fun h => (⟨1, h⟩ : AffineForm))).card = H.shifts.card
  apply Finset.card_image_of_injective
  intro i j hij
  exact congrArg AffineForm.intercept hij

/-- For X beyond every shift, all the factors have arguments between n and 2X. -/
private theorem eval_bounds (H : ShiftPattern) {n X : ℕ} (hn : n ≤ X)
    (hX : H.shifts.sup (fun h => h) ≤ X)
    (L : AffineForm) (hL : L ∈ H.toAffineSystem.forms) :
    n ≤ L.eval n ∧ L.eval n ≤ 2 * X := by
  change L ∈ H.shifts.image (fun h => (⟨1, h⟩ : AffineForm)) at hL
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hL
  have hhX : h ≤ X := (Finset.le_sup (f := fun t : ℕ => t) hh).trans hX
  simp only [AffineForm.eval, one_mul]
  omega

/-- One weighted limit for this pattern suffices. V32 removes higher prime
powers. On prime starts above X^a the remaining logarithms are each at least
a log X. The upper bound follows from log(2X) ≤ (2-a) log X eventually. -/
theorem count_limit_of_weighted (H : ShiftPattern)
    (hSlopes : H.toAffineSystem.PositiveSlopes) {σ : ℝ}
    (hCorr : Tendsto (fun X : ℕ => H.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 σ)) :
    Tendsto (fun X : ℕ =>
      (primeTupleCount H X : ℝ) * (Real.log (X : ℝ)) ^ H.shifts.card / (X : ℝ))
      atTop (𝓝 σ) := by
  have hm := primePatternMass_normalized_limit H.toAffineSystem hSlopes hCorr
  simp only [primeTupleCount_eq, ← forms_card H]
  refine LOG_WEIGHT_REMOVAL H.toAffineSystem.PrimePatternAt
    H.toAffineSystem.mangoldtProduct H.toAffineSystem.forms.card
    (fun n _ => mangoldtProduct_nonneg H.toAffineSystem n) hm ?_
  intro a ha ha1
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_ge_atTop (H.shifts.sup (fun h => h)),
    (tendsto_atTop.1 hlog) (Real.log 2 / (1 - a))] with X hX hMax hLarge
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hl : 0 ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  constructor
  · intro n _ hn hp
    unfold FiniteAffineSystem.mangoldtProduct
    calc
      _ ≤ ∏ _L ∈ H.toAffineSystem.forms, (2-a) * Real.log (X : ℝ) := by
        apply Finset.prod_le_prod
        · intro L _
          exact ArithmeticFunction.vonMangoldt_nonneg
        · intro L hL
          have hprime := hp L hL
          have hpos : 0 < (L.eval n : ℝ) := by exact_mod_cast hprime.pos
          have hu : (L.eval n : ℝ) ≤ 2 * (X : ℝ) := by
            exact_mod_cast (eval_bounds H hn hMax L hL).2
          have h2 := (div_le_iff₀ (sub_pos.mpr ha1)).mp hLarge
          rw [ArithmeticFunction.vonMangoldt_apply_prime hprime]
          calc
            _ ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log hpos hu
            _ = Real.log 2 + Real.log (X : ℝ) := Real.log_mul (by norm_num) hx.ne'
            _ ≤ _ := by linarith only [h2]
      _ = _ := by rw [Finset.prod_const]
  · intro n hn hna hp
    unfold FiniteAffineSystem.mangoldtProduct
    calc
      _ = ∏ _L ∈ H.toAffineSystem.forms, a * Real.log (X : ℝ) := by rw [Finset.prod_const]
      _ ≤ _ := by
        apply Finset.prod_le_prod
        · intro L _
          exact mul_nonneg ha.le hl
        · intro L hL
          have hnL : (n : ℝ) ≤ (L.eval n : ℝ) := by
            exact_mod_cast (eval_bounds H hn hMax L hL).1
          have hb := Real.log_le_log (Real.rpow_pos_of_pos hx a) (hna.le.trans hnL)
          rw [Real.log_rpow hx a] at hb
          rw [ArithmeticFunction.vonMangoldt_apply_prime (hp L hL)]
          exact hb

end MasterPackage.HardyLittlewood
