import OddZeta.Uniform10r3.Spine.Valuations

/-! A determinant bound for a single residue class. All valuations are on
nonzero terms, so the convention for the valuation of zero is irrelevant. -/

noncomputable section
namespace UniformOddZeta

theorem val_sum_ge {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (w : ℤ) (h : ∀ i ∈ s, f i ≠ 0 → w ≤ padicValRat p (f i))
    (hne : (∑ i ∈ s, f i) ≠ 0) : w ≤ padicValRat p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hne ⊢
    have hs : ∀ j ∈ s, f j ≠ 0 → w ≤ padicValRat p (f j) :=
      fun j hj => h j (Finset.mem_insert.mpr (Or.inr hj))
    by_cases hz : f i = 0
    · rw [hz, zero_add] at hne ⊢
      exact ih hs hne
    have hx := h i (Finset.mem_insert_self i s) hz
    by_cases ht : (∑ j ∈ s, f j) = 0
    · rw [ht, add_zero]
      exact hx
    exact (le_min hx (ih hs ht)).trans (padicValRat.min_le_padicValRat_add hne)

theorem val_prod_eq {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (hne : (∏ i ∈ s, f i) ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, padicValRat.one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at hne ⊢
    have hx : f i ≠ 0 := fun h => hne (by rw [h, zero_mul])
    have ht : (∏ j ∈ s, f j) ≠ 0 := fun h => hne (by rw [h, mul_zero])
    rw [Finset.sum_insert hi, padicValRat.mul hx ht, ih ht]

/-- Row and column costs add once each, even if the determinant has zero
entries or some permutation terms cancel. -/
theorem minor_order {k p : ℕ} [Fact p.Prime] (A : Matrix (Fin k) (Fin k) ℚ)
    (u v : Fin k → ℤ) (c : ℤ)
    (h : ∀ i j, A i j ≠ 0 → c + u i + v j ≤ padicValRat p (A i j))
    (ha : A.det ≠ 0) :
    (k : ℤ) * c + (∑ i, u i) + (∑ i, v i) ≤ padicValRat p A.det := by
  classical
  let term (σ : Equiv.Perm (Fin k)) : ℚ :=
    ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i, A (σ i) i
  have he : A.det = ∑ σ, term σ := Matrix.det_apply' A
  rw [he] at ha ⊢
  refine val_sum_ge Finset.univ term _ ?_ ha
  intro σ _ hn
  unfold term at hn ⊢
  have hs : ((Equiv.Perm.sign σ : ℤ) : ℚ) ≠ 0 := fun h₀ => hn (by rw [h₀, zero_mul])
  have ht : (∏ i, A (σ i) i) ≠ 0 := fun h₀ => hn (by rw [h₀, mul_zero])
  have hu : 0 ≤ padicValRat p ((Equiv.Perm.sign σ : ℤ) : ℚ) := by
    rw [padicValRat.of_int]
    exact Int.ofNat_nonneg _
  rw [padicValRat.mul hs ht, val_prod_eq (p := p) Finset.univ (fun i => A (σ i) i) ht]
  refine le_trans ?_ (le_add_of_nonneg_left hu)
  calc
    _ = ∑ i, (c + u (σ i) + v i) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ u]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun i hi => h (σ i) i (Finset.prod_ne_zero_iff.mp ht i hi)

end UniformOddZeta
