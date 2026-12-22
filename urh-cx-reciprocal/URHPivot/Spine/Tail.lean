import URHPivot.Spine.Support

/-!
For the original zeta and primitive character grids, the first two
integer pivot tests are theorems at every size. All indices are zero-based.
-/
set_option autoImplicit false
namespace URHConditional.Pivot

open Registry TheEndOfRH LanglandsAssembly

/-- All order-two principal minors are strictly positive in the integer matrix. -/
theorem integer_minors {c : Code} (h : PairPositive c) {m : ℕ}
    (i j : Fin m) (hij : i < j) :
    0 < wordMatrix c m i i ∧
    0 < wordMatrix c m i i * wordMatrix c m j j - wordMatrix c m j i * wordMatrix c m j i := by
  let a := matrix c m
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hq (x y : ℚ) (hne : x ≠ 0 ∨ y ≠ 0) :
      0 < x * a i i * x + x * a i j * y + y * a j i * x + y * a j j * y :=
    h m i.val j.val hij j.isLt x y hne
  have ha : 0 < a i i := by simpa using hq 1 0 (.inl one_ne_zero)
  have he : a i j = a j i := matrix_symm c m i j
  have hd : 0 < a i i * a j j - a j i * a j i := by
    have hu := hq (-(a j i)) (a i i) (.inr ha.ne')
    rw [he] at hu
    apply (mul_pos_iff_of_pos_left ha).mp
    linarith only [hu]
  have hc : 0 < common m := Nat.factorial_pos _
  let w : ℚ := (common m : ℚ) * (m:ℚ)^4
  have hw : 0 < w := by unfold w; positivity
  have scale (r s : Fin m) : (wordMatrix c m r s : ℚ) = w * a r s :=
    wordMatrix_scale c hm r s
  constructor
  · have hx : (0:ℚ) < (wordMatrix c m i i : ℚ) := by
      rw [scale]
      exact mul_pos hw ha
    exact_mod_cast hx
  · have hx : (0:ℚ) < (wordMatrix c m i i : ℚ) * (wordMatrix c m j j : ℚ) -
        (wordMatrix c m j i : ℚ) * (wordMatrix c m j i : ℚ) := by
      rw [scale, scale, scale]
      linarith only [mul_pos (pow_pos hw 2) hd]
    exact_mod_cast hx

def tailTest (c : Code) (n : ℕ) : Bool :=
  check n (stepZ (stepZ (wordMatrix c (n+2))))

theorem pass_iff_tail {c : Code} (h : PairPositive c) (n : ℕ) :
    Pass c (n+2) ↔ tailTest c n = true := by
  have hp := integer_minors h (0 : Fin (n+2)) (0 : Fin (n+1)).succ
    (by change (0:ℕ) < 0+1; decide)
  have h₂ : 0 < stepZ (wordMatrix c (n+2)) 0 0 := hp.2
  rw [pass_iff_test]
  have hm : 0 < n+2 := by omega
  simp only [test, tailTest, check, Bool.and_eq_true, decide_eq_true_eq, hm, hp.1, h₂, true_and]

theorem late_iff_tail {c : Code} (h : PairPositive c) :
    Late c ↔ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ tailTest c n = true := by
  constructor
  · intro l N
    obtain ⟨m, hm, p⟩ := l (N+2)
    refine ⟨m-2, by omega, (pass_iff_tail h _).mp ?_⟩
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ m)]
  · intro l M
    obtain ⟨n, hn, p⟩ := l M
    exact ⟨n+2, by omega, (pass_iff_tail h _).mpr p⟩

theorem zeta_tail : Cofinal zeta ↔ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ tailTest zeta.code n = true :=
  late_iff_tail zeta_pairs

theorem character_tail (D : PrimitiveDirichletFactor) :
    Cofinal (dirichlet D) ↔
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ tailTest (dirichlet D).code n = true :=
  late_iff_tail (character_pairs D)

theorem stage01_requires_zeta_tail {F : RHFamilyData} (P : Providers F)
    (h : Stage01 (full P)) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ tailTest zeta.code n = true :=
  zeta_tail.mp (zeta_necessary P h)

/-- Membership refers to the actual codes in the catalogue. -/
def Basic (c : Code) : Prop :=
  c = zeta.code ∨ ∃ D : PrimitiveDirichletFactor, c = (dirichlet D).code

theorem basic_pair {c : Code} (h : Basic c) : PairPositive c := by
  rcases h with rfl | ⟨D, rfl⟩
  · exact zeta_pairs
  · exact character_pairs D

def TailCofinal (c : Code) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ tailTest c n = true

/-- No size or descent assumption on the unclassified rows. -/
theorem stage01_iff_residual {F : RHFamilyData} (P : Providers F) :
    Stage01 (full P) ↔
      (∀ k, Basic (full P k) → TailCofinal (full P k)) ∧
      (∀ k, ¬ Basic (full P k) → ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ test (full P k) m = true) := by
  constructor
  · intro h
    refine ⟨fun k hk => (late_iff_tail (basic_pair hk)).mp (h k), ?_⟩
    intro k _ M
    obtain ⟨m, hm, hp⟩ := h k M
    exact ⟨m, hm, (pass_iff_test _ _).mp hp⟩
  · rintro ⟨hb, hr⟩ k M
    by_cases h : Basic (full P k)
    · exact (late_iff_tail (basic_pair h)).mpr (hb k h) M
    obtain ⟨m, hm, hp⟩ := hr k h M
    exact ⟨m, hm, (pass_iff_test _ _).mpr hp⟩

end URHConditional.Pivot

#print axioms URHConditional.Pivot.integer_minors
#print axioms URHConditional.Pivot.zeta_tail
#print axioms URHConditional.Pivot.character_tail
#print axioms URHConditional.Pivot.stage01_requires_zeta_tail
#print axioms URHConditional.Pivot.stage01_iff_residual
