import DonorReciprocal
import PrimitiveCharacterRate

/-!
# Uniform reciprocal mass for primitive characters

The line hypothesis bounds the low-height reciprocal weights by two.
The window count and the remaining reciprocal sum then use one constant
for all moduli up to the truncation height.
-/

set_option autoImplicit false
noncomputable section

open GlobalTheory.Mem.An
open scoped BigOperators

namespace AttackOnTPC.RHTPC

def lineMass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ℝ :=
  ∑ᶠ ρ ∈ {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T ∧
    DirichletCharacter.LFunction χ ρ = 0},
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ‖

theorem lineMass_one_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {X : ℝ} (hX : 2 ≤ X) :
    lineMass χ 1 ≤ lineMass χ X := by
  classical
  obtain ⟨_, _, h⟩ := GlobalTheory.ExplicitFormula.truncated_explicit_formula
  have hf := (h q χ hp X X hX le_rfl).1
  unfold lineMass
  refine GlobalTheory.ZeroWindow.finsum_mem_le_of_subset hf ?_
    (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ‖)
    (fun ρ => div_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
  rintro ρ ⟨hr, hs, hi, hz⟩
  exact ⟨hr, hs, hi.trans_le (by linarith only [hX]), hz⟩

-- The closed-window split from NativeDonor.reciprocal.
private theorem split_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (T : ℝ) (hT : 2 ≤ T) :
    zsumR χ 0 T (fun ρ => 1 / ‖ρ‖) ≤ zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) +
      zsumR χ 0 T (fun ρ => if 1 < |ρ.im| then 1 / ‖ρ‖ else 0) := by
  classical
  let hTfin := finite_closed χ hp T hT
  let h1fin := finite_window χ hp 0
  rw [zsumR_eq_sum_toFinset χ 0 T _ hTfin, zsumR_eq_sum_toFinset χ 0 1 _ h1fin,
    zsumR_eq_sum_toFinset χ 0 T _ hTfin]
  have eqFilter : h1fin.toFinset = hTfin.toFinset.filter (fun ρ => ¬ 1 < |ρ.im|) := by
    ext ρ
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter, zerosIn, Set.mem_setOf_eq, sub_zero,
      not_lt]
    constructor
    · rintro ⟨a, b, c, d⟩
      exact ⟨⟨a, b, by linarith, d⟩, c⟩
    · rintro ⟨⟨a, b, _, d⟩, c⟩
      exact ⟨a, b, c, d⟩
  rw [eqFilter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ρ _ => ?_
  by_cases h : 1 < |ρ.im| <;> simp [h]

private theorem low_mass (hl : NativeCharacterRate.PrimitiveLine) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) ≤ 2 * zsumR χ 0 1 (fun _ => 1) := by
  classical
  have hf := finite_window χ hp 0
  rw [zsumR_eq_sum_toFinset χ 0 1 _ hf, zsumR_eq_sum_toFinset χ 0 1 _ hf,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ hρ => ?_
  obtain ⟨hr, hs, _, hz⟩ := hf.mem_toFinset.mp hρ
  have he := hl q χ hp ρ hr hs hz
  have hb := Complex.re_le_norm ρ
  rw [mul_one, mul_comm (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact (div_le_iff₀ (hr.trans_le hb)).mpr (by linarith only [he, hb])

private theorem lineMass_closed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {X : ℝ} (hX : 2 ≤ X) :
    lineMass χ X ≤ zsumR χ 0 X (fun ρ => 1 / ‖ρ‖) := by
  classical
  have hopen : {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < X ∧
      DirichletCharacter.LFunction χ ρ = 0} ⊆ zerosIn χ 0 X := by
    rintro ρ ⟨h0, h1, hi, hz⟩
    exact ⟨h0, h1, by simpa only [sub_zero] using hi.le, hz⟩
  have hmono := GlobalTheory.ZeroWindow.finsum_mem_le_of_subset
    (finite_closed χ hp X hX) hopen (fun ρ => (zmult χ ρ : ℝ) / ‖ρ‖)
    (fun ρ => div_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
  simpa only [lineMass, zmult, zsumR, div_eq_mul_inv, one_mul] using hmono

theorem uniform_mass (hl : NativeCharacterRate.PrimitiveLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ X : ℝ, 2 ≤ X → (q : ℝ) ≤ X →
        lineMass χ X ≤ C * (1 + Real.log X)^2 := by
  obtain ⟨C, hC⟩ := zsumR_recip_le zeroCount_holds
  let B := |C| + 1
  have hB : 0 < B := by unfold B; positivity
  have hCB : C ≤ B := (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨8 * B, by positivity, ?_⟩
  intro q _ χ hp X hX hqX
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : 0 < (q : ℝ) := zero_lt_one.trans_le hq
  have hx1 : 1 ≤ X := by linarith only [hX]
  have hx0 : 0 < X := zero_lt_one.trans_le hx1
  have hu := Real.log_nonneg hx1
  have hQ := Real.log_le_log hq0 hqX
  have h3 : 0 ≤ Real.log (3 * (q : ℝ)) := Real.log_nonneg (by linarith only [hq])
  have hlow : Real.log (3 * (q : ℝ)) ≤ 2 * (1 + Real.log X)^2 := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hq0.ne']
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3),
      hQ, hu, sq_nonneg (Real.log X)]
  have hs : Real.log ((q : ℝ) * X)^2 ≤ (2 * (1 + Real.log X))^2 := by
    refine pow_le_pow_left₀ (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq hx1)) ?_ 2
    rw [Real.log_mul hq0.ne' hx0.ne']
    linarith only [hQ]
  obtain ⟨htail, hcount⟩ := hC q χ hp X hX
  calc
    _ ≤ zsumR χ 0 X (fun ρ => 1 / ‖ρ‖) := lineMass_closed χ hp hX
    _ ≤ 2 * (C * Real.log (3 * (q : ℝ))) + C * Real.log ((q : ℝ) * X)^2 :=
      (split_mass χ hp X hX).trans (add_le_add
        ((low_mass hl χ hp).trans (mul_le_mul_of_nonneg_left hcount (by norm_num))) htail)
    _ ≤ 2 * (B * (2 * (1 + Real.log X)^2)) + B * (2 * (1 + Real.log X))^2 :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul hCB hlow h3 hB.le) (by norm_num))
        (mul_le_mul hCB hs (sq_nonneg _) hB.le)
    _ = _ := by ring

end AttackOnTPC.RHTPC
end
