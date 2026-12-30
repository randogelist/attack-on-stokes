import CollatzDeltaOne.Spine.Witness

/-! Clear a positive slope once for an arbitrary choice of deadlines.
The time-zero hit at 1 handles the entire finite initial interval. -/
namespace CollatzDeltaOne.Single.Prefix
open Filter
set_option autoImplicit false

private theorem early_count {X M : ℕ} (h : X ≤ M) (T : ℕ) :
    X ≤ M * (witnessed X T).card := by
  by_cases hx : X = 0
  · subst X
    exact Nat.zero_le _
  have h1 : 1 ∈ witnessed X T :=
    (mem_witnessed X T 1).mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,Nat.pos_of_ne_zero hx⟩,
      0, Finset.mem_range.mpr (Nat.succ_pos T), rfl⟩
  have hc : 1 ≤ (witnessed X T).card := Finset.card_pos.mpr ⟨1,h1⟩
  exact h.trans ((Nat.mul_one M).symm.le.trans (Nat.mul_le_mul_left M hc))

private theorem clear_slope {a : ℝ} {m X c : ℕ} (hm : 1 ≤ (m:ℝ)*a)
    (h : a * (X:ℝ) ≤ (c:ℝ)) : X ≤ m*c := by
  have hx : (X:ℝ) ≤ (m:ℝ)*(c:ℝ) := by
    calc
      _ = 1 * (X:ℝ) := (one_mul _).symm
      _ ≤ ((m:ℝ)*a) * (X:ℝ) := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg X)
      _ = (m:ℝ)*(a*(X:ℝ)) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)
  exact_mod_cast hx

theorem counts_of_slope (τ : ℕ → ℕ) {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ X : ℕ in atTop, a * (X:ℝ) ≤ ((witnessed X (τ X)).card:ℝ)) :
    ∃ M : ℕ, 0 < M ∧ ∀ X : ℕ, X ≤ M * (witnessed X (τ X)).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨m,hm⟩ := exists_nat_ge (1/a)
  have hp : 0 < m := Nat.cast_pos.mp ((one_div_pos.mpr ha).trans_le hm)
  have hma : 1 ≤ (m:ℝ)*a := (div_le_iff₀ ha).mp hm
  refine ⟨max m N,hp.trans_le (le_max_left _ _),?_⟩
  intro X
  by_cases hx : N ≤ X
  · exact (clear_slope hma (hN X hx)).trans (Nat.mul_le_mul_right _ (le_max_left m N))
  · exact early_count ((lt_of_not_ge hx).le.trans (le_max_right m N)) (τ X)

end CollatzDeltaOne.Single.Prefix
