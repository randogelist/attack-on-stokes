import DonorReciprocalBase

noncomputable section

open GlobalTheory.Mem.An
open scoped BigOperators

namespace NativeDonor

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

/-- For a fixed primitive character the low-lying zeros contribute a fixed
real constant. Summing reciprocal weights on the remaining windows costs
the square of the logarithm of the truncation height. -/
theorem reciprocal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) :
    ∃ B K : ℝ, 0 ≤ B ∧ 1 ≤ K ∧ ∀ T : ℝ, 2 ≤ T →
      (∑ᶠ ρ ∈ {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T ∧
        DirichletCharacter.LFunction χ ρ = 0},
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ‖) ≤
        B * (K + Real.log T)^2 := by
  classical
  obtain ⟨C, hC⟩ := zsumR_recip_le zeroCount_holds
  let S := zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖)
  let K := 1 + Real.log (q : ℝ)
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hK : 1 ≤ K := by dsimp [K]; linarith [Real.log_nonneg hq]
  refine ⟨|S| + |C|, K, by positivity, hK, ?_⟩
  intro T hT
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hqT : 0 ≤ Real.log ((q : ℝ) * T) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith))
  have hlogeq : Real.log ((q : ℝ) * T) = Real.log (q : ℝ) + Real.log T :=
    Real.log_mul (by linarith) (by linarith)
  have hsq : Real.log ((q : ℝ) * T)^2 ≤ (K + Real.log T)^2 := by
    apply pow_le_pow_left₀ hqT _ 2
    rw [hlogeq]
    dsimp [K]
    linarith
  have hsq1 : 1 ≤ (K + Real.log T)^2 := by
    have h := pow_le_pow_left₀ (a := (1 : ℝ)) zero_le_one
      (show 1 ≤ K + Real.log T by linarith) 2
    simpa using h
  have hS : S ≤ |S| * (K + Real.log T)^2 :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hsq1)
  have hc : C * Real.log ((q : ℝ) * T)^2 ≤ |C| * (K + Real.log T)^2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hsq (abs_nonneg _))
  have hopen : {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T ∧
      DirichletCharacter.LFunction χ ρ = 0} ⊆ zerosIn χ 0 T := by
    rintro ρ ⟨h0,h1,hi,hz⟩
    exact ⟨h0, h1, by simpa only [sub_zero] using hi.le, hz⟩
  have hmono := GlobalTheory.ZeroWindow.finsum_mem_le_of_subset
    (finite_closed χ hp T hT) hopen (fun ρ => (zmult χ ρ : ℝ) / ‖ρ‖)
    (fun ρ => div_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
  have hclosed :
      (∑ᶠ ρ ∈ {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T ∧
        DirichletCharacter.LFunction χ ρ = 0},
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ‖) ≤
        zsumR χ 0 T (fun ρ => 1 / ‖ρ‖) := by
    simpa only [zmult, zsumR, div_eq_mul_inv, one_mul] using hmono
  have hsplit := split_mass χ hp T hT
  have htail := (hC q χ hp T hT).1
  calc
    _ ≤ zsumR χ 0 T (fun ρ => 1 / ‖ρ‖) := hclosed
    _ ≤ S + C * Real.log ((q : ℝ) * T)^2 :=
      hsplit.trans (add_le_add le_rfl htail)
    _ ≤ |S| * (K + Real.log T)^2 + |C| * (K + Real.log T)^2 := add_le_add hS hc
    _ = _ := by ring

end NativeDonor
end

#print axioms NativeDonor.reciprocal
#print axioms GlobalTheory.ExplicitFormula.truncated_explicit_formula
#print axioms GlobalTheory.ZeroWindow.count_zeros_window
