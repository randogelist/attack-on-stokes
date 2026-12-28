/- Optional suffix to Compare.lean. Both targets are checked for exact type
   equality with their counterparts in the submission. Only the proof of the
   unit-product implication changes, using the project's explicit inequalities. -/
namespace MetricsMatched
open OMA.S_arxiv_1812_05203

lemma temp {n : ℕ} (α : Fin n → ℂ) (hp : (∏ i : Fin n, ‖α i‖) = 1)
    (h : ∀ i, ‖α i‖ ≤ 1) : IsTempered α := by
  classical
  intro j
  have rest : (∏ i ∈ (Finset.univ : Finset (Fin n)).erase j, ‖α i‖) ≤ 1 :=
    Finset.prod_le_one (fun i _ => norm_nonneg (α i)) (fun i _ => h i)
  have he := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun i => ‖α i‖) (Finset.mem_univ j)
  have hl : (1 : ℝ) ≤ ‖α j‖ := by
    calc
      1 = ∏ i : Fin n, ‖α i‖ := hp.symm
      _ = ‖α j‖ * (∏ i ∈ (Finset.univ : Finset (Fin n)).erase j, ‖α i‖) := he.symm
      _ ≤ ‖α j‖ * 1 := mul_le_mul_of_nonneg_left rest (norm_nonneg _)
      _ = ‖α j‖ := mul_one _
  exact le_antisymm (h j) hl

theorem satakeCriterion :
    ∀ (n : ℕ) (α : Fin n → ℂ), (∏ i : Fin n, ‖α i‖) = 1 →
      (IsTempered α ↔ HasSubexponentialPowerSums α) ∧
      (IsTempered α ↔ ∀ i : Fin n, ‖α i‖ ≤ 1) := by
  intro n α hp
  refine ⟨⟨fun h R hR => ⟨n, fun k => ?_⟩, fun h => ?_⟩, fun h i => (h i).le, ?_⟩
  · have h1 : ‖OMA.S_arxiv_1812_05203.powerSum α k‖ ≤ n := by
      refine (norm_sum_le _ _).trans ?_
      simp [norm_pow, show ∀ i, ‖α i‖ = 1 from h]
    have h2 : 1 ≤ R ^ k := one_le_pow₀ hR.le
    have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  · exact temp α hp (OMA_Helpers.bound α h)
  · exact temp α hp

end MetricsMatched

open Lean in
run_cmd do
  for (a, b) in [(``OMA_Helpers.temp, ``MetricsMatched.temp),
                 (``satakeCriterion, ``MetricsMatched.satakeCriterion)] do
    let x ← getConstInfo a
    let y ← getConstInfo b
    unless Expr.equal x.type y.type do
      throwError "Different types for {a} and {b}"
    IO.println s!"Identical types for {a} and {b}"

#print axioms MetricsMatched.temp
#print axioms MetricsMatched.satakeCriterion
