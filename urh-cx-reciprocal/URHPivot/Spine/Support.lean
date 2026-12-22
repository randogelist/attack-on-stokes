import URHPivot.Spine.Pairs

/-! Reduction to mixed directions with at least three nonzero coordinates. -/
set_option autoImplicit false
namespace URHConditional.Pivot

open Registry TheEndOfRH LanglandsAssembly

/-- The two signs force the first two indices to be different. -/
def MixedThree {m : ℕ} (v : Fin m → ℚ) : Prop :=
  ∃ i j k : Fin m, v i < 0 ∧ 0 < v j ∧ k ≠ i ∧ k ≠ j ∧ v k ≠ 0

def MixedThreeTest (c : Code) (m : ℕ) : Prop :=
  ∀ v : Fin m → ℚ, MixedThree v → 0 < form (matrix c m) v

private theorem sum_on_two {m : ℕ} {i j : Fin m} (hne : i ≠ j)
    (f : Fin m → ℚ) (hz : ∀ k, k ≠ i → k ≠ j → f k = 0) :
    (∑ k, f k) = f i + f j := by
  calc
    _ = ∑ k ∈ ({i, j} : Finset (Fin m)), f k := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro k _ hnot
      exact hz k (fun e => hnot (by simp [e])) (fun e => hnot (by simp [e]))
    _ = _ := by
      rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hne),
        Finset.sum_singleton]

/-- Restrict both sums to the two coordinates, in increasing order. -/
theorem positive_on_two {c : Code} (hp : PairPositive c) {m : ℕ}
    (v : Fin m → ℚ) (i j : Fin m) (hij : i < j)
    (hne : v i ≠ 0 ∨ v j ≠ 0) (hz : ∀ k, k ≠ i → k ≠ j → v k = 0) :
    0 < form (matrix c m) v := by
  let f (r s : Fin m) := v r * matrix c m r s * v s
  have outer : (∑ r, ∑ s, f r s) = (∑ s, f i s) + (∑ s, f j s) := by
    refine sum_on_two hij.ne (fun r => ∑ s, f r s) ?_
    intro r hri hrj
    simp only [f, hz r hri hrj, zero_mul, Finset.sum_const_zero]
  have inner (r : Fin m) : (∑ s, f r s) = f r i + f r j := by
    refine sum_on_two hij.ne (f r) ?_
    intro s hsi hsj
    simp only [f, hz s hsi hsj, mul_zero]
  change 0 < ∑ r, ∑ s, f r s
  rw [outer, inner i, inner j, ← add_assoc]
  exact hp m i.val j.val hij j.isLt (v i) (v j) hne

theorem mixed_iff_three {c : Code} (hp : PairPositive c) (m : ℕ) :
    MixedTest c m ↔ MixedThreeTest c m := by
  constructor
  · intro test v h
    obtain ⟨i, j, _, hi, hj, _⟩ := h
    exact test v ⟨i, j, hi, hj⟩
  · intro test v mix
    by_cases h : MixedThree v
    · exact test v h
    obtain ⟨i, j, hi, hj⟩ := mix
    have ne : i ≠ j := by
      intro e
      subst j
      exact lt_asymm hi hj
    have hz (k : Fin m) (hki : k ≠ i) (hkj : k ≠ j) : v k = 0 := by
      by_contra hk
      exact h ⟨i, j, k, hi, hj, hki, hkj, hk⟩
    rcases lt_or_gt_of_ne ne with hij | hji
    · exact positive_on_two hp v i j hij (.inl hi.ne) hz
    · exact positive_on_two hp v j i hji (.inl hj.ne') (fun k a b => hz k b a)

theorem zeta_iff_three (m : ℕ) (hm : 1 ≤ m) :
    Pass zeta.code m ↔ MixedThreeTest zeta.code m :=
  (zeta_iff m hm).trans (mixed_iff_three zeta_pairs m)

theorem character_iff_three (D : PrimitiveDirichletFactor) (m : ℕ) (hm : 1 ≤ m) :
    Pass (dirichlet D).code m ↔ MixedThreeTest (dirichlet D).code m :=
  (character_iff D m hm).trans (mixed_iff_three (character_pairs D) m)

private theorem three_vacuous (c : Code) (m : ℕ) (hm : m ≤ 2) : MixedThreeTest c m := by
  intro v h
  obtain ⟨i, j, k, hi, hj, hki, hkj, _⟩ := h
  have hij : i.val ≠ j.val := by
    intro e
    have he : i = j := Fin.ext e
    subst j
    exact lt_asymm hi hj
  have ki : k.val ≠ i.val := fun e => hki (Fin.ext e)
  have kj : k.val ≠ j.val := fun e => hkj (Fin.ext e)
  have bi := i.isLt
  have bj := j.isLt
  have bk := k.isLt
  omega

theorem zeta_pass_small (m : ℕ) (hm : 1 ≤ m) (hs : m ≤ 2) : Pass zeta.code m :=
  (zeta_iff_three m hm).mpr (three_vacuous _ m hs)

theorem character_pass_small (D : PrimitiveDirichletFactor) (m : ℕ)
    (hm : 1 ≤ m) (hs : m ≤ 2) : Pass (dirichlet D).code m :=
  (character_iff_three D m hm).mpr (three_vacuous _ m hs)

end URHConditional.Pivot

#print axioms URHConditional.Pivot.positive_on_two
#print axioms URHConditional.Pivot.zeta_iff_three
#print axioms URHConditional.Pivot.character_iff_three
#print axioms URHConditional.Pivot.zeta_pass_small
#print axioms URHConditional.Pivot.character_pass_small
