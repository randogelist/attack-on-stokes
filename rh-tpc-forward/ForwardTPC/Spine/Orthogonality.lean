import ForwardTPC.Spine.Imprimitive
import AttackOnTPC.RHTPC.Spine.RowLimit

/-!
# Character orthogonality for the row at −2

For odd q the inverse of −2 is a unit. Its character value has norm one,
so averaging the uniform twist bound introduces no loss in q.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace AttackOnTPC.RHTPC

private theorem psiRow_eq_residueSum (X q : ℕ) :
    psiRow X q = ∑ n ∈ Finset.Icc 1 X,
      ArithmeticFunction.vonMangoldt.residueClass (-2 : ZMod q) n := by
  have hi : Finset.Ioc 0 X = Finset.Icc 1 X := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [psiRow, hi, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  have he : q ∣ n + 2 ↔ (n : ZMod q) = -2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_two, eq_neg_iff_add_eq_zero]
  simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply,
    Set.mem_ofPred_eq, he]

private theorem cast_psiRow {q : ℕ} [NeZero q] (X : ℕ) (hu : IsUnit (-2 : ZMod q)) :
    (psiRow X q : ℂ) = (q.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ q, χ ((-2 : ZMod q)⁻¹) * fwdTwist χ X := by
  rw [psiRow_eq_residueSum, Complex.ofReal_sum]
  calc
    _ = ∑ n ∈ Finset.Icc 1 X, (q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q, χ ((-2 : ZMod q)⁻¹) * χ (n : ZMod q) *
          (ArithmeticFunction.vonMangoldt n : ℂ) :=
      Finset.sum_congr rfl fun n _ => ArithmeticFunction.vonMangoldt.residueClass_apply hu n
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [fwdTwist, Nat.floor_natCast, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring

private theorem row_average_bound {q : ℕ} [NeZero q] (X : ℕ) (hu : IsUnit (-2 : ZMod q))
    {B : ℝ} (hb : ∀ χ : DirichletCharacter ℂ q,
      ‖fwdTwist χ X - (if χ = 1 then ((X : ℝ) : ℂ) else 0)‖ ≤ B) :
    |psiRow X q - (X : ℝ) / (q.totient : ℝ)| ≤ B := by
  have hui : IsUnit ((-2 : ZMod q)⁻¹) :=
    IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ hu)
  have hone : (1 : DirichletCharacter ℂ q) ((-2 : ZMod q)⁻¹) = 1 :=
    MulChar.one_apply hui
  have hmain : (∑ χ : DirichletCharacter ℂ q,
      χ ((-2 : ZMod q)⁻¹) * (if χ = 1 then ((X : ℝ) : ℂ) else 0)) = ((X : ℝ) : ℂ) := by
    simp [mul_ite, hone]
  let e (χ : DirichletCharacter ℂ q) :=
    fwdTwist χ X - (if χ = 1 then ((X : ℝ) : ℂ) else 0)
  have he : ((psiRow X q - (X : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ ((-2 : ZMod q)⁻¹) * e χ := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, cast_psiRow X hu]
    simp only [e, mul_sub, Finset.sum_sub_distrib, hmain]
    simp only [Complex.ofReal_natCast]
    ring
  have ht : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hi : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  calc
    _ = ‖((psiRow X q - (X : ℝ) / (q.totient : ℝ) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    _ = (q.totient : ℝ)⁻¹ * ‖∑ χ : DirichletCharacter ℂ q, χ ((-2 : ZMod q)⁻¹) * e χ‖ := by
      rw [he, norm_mul, norm_inv, Complex.norm_natCast]
    _ ≤ (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q, ‖χ ((-2 : ZMod q)⁻¹) * e χ‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hi
    _ ≤ (q.totient : ℝ)⁻¹ * ∑ _χ : DirichletCharacter ℂ q, B := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hi
      intro χ _
      have hn : ‖χ ((-2 : ZMod q)⁻¹)‖ = 1 := DirichletCharacter.unit_norm_eq_one χ hui.unit
      rw [norm_mul, hn, one_mul]
      exact hb χ
    _ = B := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q,
        ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

theorem uniform_psiRow (hl : NativeCharacterRate.PrimitiveLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ X q : ℕ, 2 ≤ X → Odd q → q ≤ X →
      |psiRow X q - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * (Real.sqrt X * (1 + Real.log X)^2) := by
  obtain ⟨C, hC, hc⟩ := uniform_all_characters hl
  refine ⟨C, hC, ?_⟩
  intro X q hX hq hqX
  have hq0 : q ≠ 0 := by
    obtain ⟨k, hk⟩ := hq
    omega
  letI : NeZero q := ⟨hq0⟩
  have h2 : IsUnit (2 : ZMod q) := by
    simpa only [Nat.cast_two] using (ZMod.isUnit_iff_coprime 2 q).mpr hq.coprime_two_left
  refine row_average_bound X h2.neg fun χ => ?_
  exact hc q χ X (by exact_mod_cast hX) (by exact_mod_cast hqX)

end AttackOnTPC.RHTPC
