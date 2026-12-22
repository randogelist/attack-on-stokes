import URHPivot.Spine.Transfer
import URHPivot.Spine.Diagonal

/-! Exclude unmixed directions on the original character rows. -/
set_option autoImplicit false
namespace URHConditional.Pivot

open Registry TheEndOfRH LanglandsAssembly

def Mixed {m : ℕ} (v : Fin m → ℚ) : Prop := ∃ i j, v i < 0 ∧ 0 < v j

theorem entry_nonneg {c : Code} {D : ℕ} (h : Upper c D) (b : D ≤ c.bias)
    (m i j : ℕ) (hm : 1 ≤ m) : 0 ≤ grid c m i j := by
  have hi := word_nonneg h b m i hm
  have hj := word_nonneg h b m j hm
  unfold grid sample
  split <;> positivity

theorem form_positive_of_unmixed {c : Code} {D : ℕ} (h : Upper c D) (b : D ≤ c.bias)
    {m : ℕ} (hm : 1 ≤ m) (v : Fin m → ℚ) (hv : v ≠ 0) (hn : ¬ Mixed v) :
    0 < form (matrix c m) v := by
  have ex : ∃ k, v k ≠ 0 := by
    by_contra! hz
    exact hv (funext hz)
  obtain ⟨k, hk⟩ := ex
  have term (i j : Fin m) : 0 ≤ v i * matrix c m i j * v j := by
    have hij : 0 ≤ v i * v j := by
      rcases lt_or_ge (v i) 0 with hi | hi
      · have hj : v j ≤ 0 := le_of_not_gt (fun e => hn ⟨i, j, hi, e⟩)
        exact mul_nonneg_of_nonpos_of_nonpos hi.le hj
      rcases lt_or_eq_of_le hi with hi | hi
      · have hj : 0 ≤ v j := le_of_not_gt (fun e => hn ⟨j, i, e, hi⟩)
        exact mul_nonneg hi.le hj
      · rw [← hi, zero_mul]
    rw [mul_right_comm]
    exact mul_nonneg hij (entry_nonneg h b m i.val j.val hm)
  have diag : 0 < v k * matrix c m k k * v k := by
    rw [mul_right_comm, ← pow_two]
    exact mul_pos (sq_pos_of_ne_zero hk) (diagonal_pos h b m k.val hm)
  unfold form
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => term i j)
    ⟨k, Finset.mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun j _ => term k j) ⟨k, Finset.mem_univ _, diag⟩

def MixedTest (c : Code) (m : ℕ) : Prop :=
  ∀ v : Fin m → ℚ, Mixed v → 0 < form (matrix c m) v

theorem pass_iff_mixed {c : Code} {D : ℕ} (h : Upper c D) (b : D ≤ c.bias)
    (m : ℕ) (hm : 1 ≤ m) : Pass c m ↔ MixedTest c m := by
  rw [pass_iff_positive]
  constructor
  · intro hp v mix
    apply hp.2 v
    intro hz
    obtain ⟨i, _, hi, _⟩ := mix
    rw [hz] at hi
    exact (lt_irrefl (0 : ℚ)) hi
  · intro testMixed
    refine ⟨hm, ?_⟩
    intro v hv
    by_cases mix : Mixed v
    · exact testMixed v mix
    · exact form_positive_of_unmixed h b hm v hv mix

theorem character_unmixed (D : PrimitiveDirichletFactor)
    (m : ℕ) (hm : 1 ≤ m) (v : Fin m → ℚ) (hv : v ≠ 0) (hn : ¬ Mixed v) :
    0 < form (matrix (dirichlet D).code m) v := by
  refine form_positive_of_unmixed (character_upper D) ?_ hm v hv hn
  change 1 ≤ 12 * (5 + ⌈Real.log (D.modulus : ℝ)⌉₊)
  omega

theorem character_iff (D : PrimitiveDirichletFactor) (m : ℕ) (hm : 1 ≤ m) :
    Pass (dirichlet D).code m ↔ MixedTest (dirichlet D).code m := by
  refine pass_iff_mixed (character_upper D) ?_ m hm
  change 1 ≤ 12 * (5 + ⌈Real.log (D.modulus : ℝ)⌉₊)
  omega

theorem zeta_iff (m : ℕ) (hm : 1 ≤ m) :
    Pass zeta.code m ↔ MixedTest zeta.code m :=
  pass_iff_mixed zeta_upper (by change 1 ≤ (60 : ℕ); decide) m hm

/-- All indices and the exact fixed biases from the eight-tag catalogue. -/
theorem full_registry_iff {F : RHFamilyData} (P : Registry.Providers F)
    (size : ∀ k, Upper (Registry.full P k) (Registry.full P k).bias) :
    Stage01 (Registry.full P) ↔
      ∀ k M : ℕ, ∃ m : ℕ, M ≤ m ∧ 1 ≤ m ∧ MixedTest (Registry.full P k) m := by
  constructor
  · intro a k M
    obtain ⟨m, hm, hp⟩ := a k M
    exact ⟨m, hm, hp.1, (pass_iff_mixed (size k) le_rfl m hp.1).mp hp⟩
  · intro a k M
    obtain ⟨m, hm, h1, ht⟩ := a k M
    exact ⟨m, hm, (pass_iff_mixed (size k) le_rfl m h1).mpr ht⟩

theorem zeta_mixed_necessary {F : RHFamilyData} (P : Registry.Providers F)
    (h : Stage01 (Registry.full P)) (M : ℕ) :
    ∃ m : ℕ, M ≤ m ∧ 1 ≤ m ∧ MixedTest zeta.code m := by
  obtain ⟨m, hm, hp⟩ := Registry.zeta_necessary P h M
  exact ⟨m, hm, hp.1, (zeta_iff _ hp.1).mp hp⟩

end URHConditional.Pivot

#print axioms URHConditional.Pivot.character_unmixed
#print axioms URHConditional.Pivot.character_iff
#print axioms URHConditional.Pivot.full_registry_iff
