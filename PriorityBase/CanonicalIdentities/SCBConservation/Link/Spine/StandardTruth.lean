import SCBConservation.Link.Spine.Ackermann
import SCBConservation.Link.Spine.Axioms

/-!
The range of the Ackermann map realizes the domain selected by HF.atZero.
Transport the shifted variables and their binders along that map, so that
a proof of the relativized formula gives its ordinary arithmetic truth.
-/
set_option autoImplicit false
namespace SCBConservation.Link.Universe

private theorem adj_zero (ρ : EnvV) :
    sat (HF.closedUnderAdjunction 0) ρ ↔ AdjV (ρ 0) := by
  simp [HF.closedUnderAdjunction, sat_conj, sat_ex, sat_bi,
    sat_disj, sat_neg, sat, AdjV, Function.update]

private theorem adj_one (ρ : EnvV) :
    sat (HF.closedUnderAdjunction 1) ρ ↔ AdjV (ρ 1) := by
  simp [HF.closedUnderAdjunction, sat_conj, sat_ex, sat_bi,
    sat_disj, sat_neg, sat, AdjV, Function.update]

private theorem at_zero (ρ : EnvV) (hz : ρ 0 = ZFSet.range code) :
    sat HF.atZero ρ := by
  have h : sat HF.atZero ρ ↔
      AdjV (ρ 0) ∧ ∀ v : V, AdjV v → ∀ z : V, z ∈ ρ 0 → z ∈ v := by
    simp [HF.atZero, sat_conj, adj_zero, adj_one, sat, Function.update]
  rw [h, hz]
  exact ⟨adj_code, least_code⟩

/-- Prove the update identity on natural numbers before converting the
standard model's carrier. Both rewrite rules then see the same codomain. -/
private theorem update_code (ρ : EnvV) (σ : ℕ → ℕ) (i n : ℕ)
    (ha : ∀ j : ℕ, ρ (j+1) = code (σ j)) :
    ∀ j : ℕ, Function.update ρ (i+1) (code n) (j+1) =
      code (Function.update σ i n j) := by
  intro j
  by_cases he : j = i
  · subst j
    simp only [Function.update_self]
  · have hn : j+1 ≠ i+1 := fun hji => he (Nat.succ.inj hji)
    rw [Function.update_of_ne hn, Function.update_of_ne he, ha j]

private theorem inside_iff (φ : F) (ρ : EnvV) (σ : Env Standard.hf)
    (hz : ρ 0 = ZFSet.range code) (ha : ∀ i : ℕ, ρ (i+1) = code (σ i)) :
    sat (HF.inside φ) ρ ↔ eval Standard.hf φ σ := by
  induction φ generalizing ρ σ with
  | bot => exact Iff.rfl
  | eqv i j =>
    change ρ (i+1) = ρ (j+1) ↔ σ i = σ j
    rw [ha i, ha j]
    exact code_injective.eq_iff
  | mem i j =>
    change ρ (i+1) ∈ ρ (j+1) ↔ Nat.testBit (σ j) (σ i) = true
    rw [ha i, ha j]
    exact mem_code (σ i) (σ j)
  | imp p q ip iq =>
    exact imp_congr (ip ρ σ hz ha) (iq ρ σ hz ha)
  | all i p ih =>
    have hzero : (0 : ℕ) ≠ i+1 := Ne.symm (Nat.succ_ne_zero i)
    have step (n : Standard.hf.carrier) :
        sat (HF.inside p) (Function.update ρ (i+1) (code n)) ↔
          eval Standard.hf p (Function.update σ i n) := by
      apply ih
      · rw [Function.update_of_ne hzero, hz]
      · exact update_code ρ σ i n ha
    simp only [HF.inside, sat, eval, Function.update_self, Function.update_of_ne hzero, hz]
    constructor
    · intro h n
      exact (step n).mp (h (code n) (ZFSet.mem_range_self (f := code) n))
    · intro h a ha'
      obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp ha'
      exact (step n).mpr (h n)

/-- Every ZFC derivation of the HF translation is sound for the project's
standard bit-membership interpretation, under every assignment. -/
theorem standard_truth {φ : F} (h : Proves ZFC (HF.sentence φ)) :
    Holds Standard.hf φ := by
  intro σ
  let ρ : EnvV := fun
    | 0 => ZFSet.range code
    | i+1 => code (σ i)
  have ht := valid h models_zfc ρ (ρ 0)
  rw [Function.update_eq_self] at ht
  exact (inside_iff φ ρ σ rfl (fun _ => rfl)).mp (ht (at_zero ρ rfl))

end SCBConservation.Link.Universe
