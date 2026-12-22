import URHPivot.Spine.Embed
import URHPivot.Spine.LinearSolve
import URHPivot.Spine.Orthogonal
import URHPivot.Spine.Tail

/-! Eliminate an entire quarter of the coordinates without changing Pass. -/
set_option autoImplicit false
namespace URHConditional.Pivot

open Registry TheEndOfRH LanglandsAssembly

/-- For each choice of the first 3n coordinates the last n satisfy this linear system. -/
def Stationary (c : Code) (n : ℕ) (v : Fin (4*n) → ℚ) : Prop :=
  ∀ i : Fin n, (∑ j, matrix c (4*n) (highIdx i) j * v j) = 0

def ReducedTest (c : Code) (n : ℕ) : Prop :=
  ∀ v : Fin (4*n) → ℚ, MixedThree v → Stationary c n v → 0 < form (matrix c (4*n)) v

theorem form_lift {n : ℕ} (c : Code) (x : Fin n → ℚ) :
    form (matrix c (4*n)) (liftHigh x) = form (lastBlock c n) x := by
  let a := matrix c (4*n)
  have he (i : Fin (4*n)) :
      (∑ j, liftHigh x i * a i j * liftHigh x j) =
        (∑ j, a i j * liftHigh x j) * liftHigh x i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  change (∑ i, ∑ j, liftHigh x i * a i j * liftHigh x j) = _
  simp_rw [he]
  rw [high_sum x (fun i => ∑ j, a i j * liftHigh x j)]
  unfold form
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [high_sum x (a (highIdx i)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold a
  rw [high_entry]
  ring

theorem split_high {n : ℕ} (c : Code) (hp : Positive (lastBlock c n))
    (v : Fin (4*n) → ℚ) :
    ∃ (u : Fin (4*n) → ℚ) (x : Fin n → ℚ), Stationary c n u ∧ v = u + liftHigh x ∧
      form (matrix c (4*n)) v = form (matrix c (4*n)) u + form (lastBlock c n) x := by
  let a := matrix c (4*n)
  obtain ⟨x, hx⟩ := solve_positive _ hp (fun i => ∑ j, a (highIdx i) j * v j)
  let u := v - liftHigh x
  have hs : Stationary c n u := by
    intro i
    change (∑ j, a (highIdx i) j * (v - liftHigh x) j) = 0
    rw [dot_sub, high_sum x (a (highIdx i)), sub_eq_zero]
    exact (hx i).symm
  have hv : v = u + liftHigh x := (sub_add_cancel v _).symm
  refine ⟨u, x, hs, hv, ?_⟩
  have hcross (i : Fin (4*n)) : (∑ j, a i j * u j) * liftHigh x i = 0 := by
    by_cases h : 3*n ≤ i.val
    · let k : Fin n := ⟨i.val - 3*n, by omega⟩
      have he : highIdx k = i := by
        apply Fin.ext
        change 3*n + (i.val - 3*n) = i.val
        omega
      have hz := hs k
      rw [he] at hz
      exact mul_eq_zero_of_left hz _
    · rw [liftHigh, dif_neg h, mul_zero]
  rw [hv, form_orthogonal _ (matrix_symm _ _) u (liftHigh x) hcross, form_lift]

theorem pass_iff_reduced {n : ℕ} (c : Code) (hn : 8 ≤ n)
    (hp : Positive (lastBlock c n))
    (hthree : Pass c (4*n) ↔ MixedThreeTest c (4*n))
    (excluded : ∀ u : Fin (4*n) → ℚ, u ≠ 0 → ¬ MixedThree u → 0 < form (matrix c (4*n)) u) :
    Pass c (4*n) ↔ ReducedTest c n := by
  constructor
  · intro pass v mix _
    exact hthree.mp pass v mix
  · intro red
    refine rationalElimination c (4*n) (by omega) ?_
    intro v hv
    obtain ⟨u, x, hs, hvu, he⟩ := split_high c hp v
    change 0 < form (matrix c (4*n)) v
    rw [he]
    by_cases hz : u = 0
    · have hx : x ≠ 0 := by
        intro e
        apply hv
        rw [hvu, hz, e, zero_add]
        funext i
        simp [liftHigh]
      rw [hz, show form (matrix c (4*n)) 0 = 0 by simp [form], zero_add]
      exact hp x hx
    · have hu : 0 < form (matrix c (4*n)) u := by
        by_cases mix : MixedThree u
        · exact red u mix hs
        · exact excluded u hz mix
      apply add_pos_of_pos_of_nonneg hu
      by_cases h : x = 0
      · simp [h, form]
      · exact (hp x h).le

theorem excluded_positive {c : Code} {m : ℕ} (pair : PairPositive c)
    (hm : 1 ≤ m) (size : Upper c 1) (bias : 1 ≤ c.bias)
    (u : Fin m → ℚ) (hu : u ≠ 0) (hn : ¬ MixedThree u) :
    0 < form (matrix c m) u := by
  by_cases mix : Mixed u
  · obtain ⟨i, j, hi, hj⟩ := mix
    have ne : i ≠ j := by
      intro e
      subst j
      exact lt_asymm hi hj
    have hz (k : Fin m) (hki : k ≠ i) (hkj : k ≠ j) : u k = 0 := by
      by_contra hk
      exact hn ⟨i, j, k, hi, hj, hki, hkj, hk⟩
    rcases lt_or_gt_of_ne ne with hij | hji
    · exact positive_on_two pair u i j hij (.inl hi.ne) hz
    · exact positive_on_two pair u j i hji (.inl hj.ne') (fun k a b => hz k b a)
  · exact form_positive_of_unmixed size bias hm u hu mix

theorem zeta_reduced (n : ℕ) (hn : 8 ≤ n) :
    Pass zeta.code (4*n) ↔ ReducedTest zeta.code n :=
  pass_iff_reduced _ hn (zeta_last_block _ hn) (zeta_iff_three _ (by omega))
    (excluded_positive zeta_pairs (by omega) zeta_upper (by change 1 ≤ (60:ℕ); decide))

theorem character_reduced (D : PrimitiveDirichletFactor) (n : ℕ) (hn : 8 ≤ n) :
    Pass (dirichlet D).code (4*n) ↔ ReducedTest (dirichlet D).code n := by
  exact pass_iff_reduced _ hn (character_last_block _ _ hn) (character_iff_three _ _ (by omega))
    (excluded_positive (character_pairs D) (by omega) (character_upper D)
      (by change 1 ≤ 12 * (5 + ⌈Real.log (D.modulus : ℝ)⌉₊); omega))

/-- The arithmetic input that remains on the two explicit kinds of rows.
Grid sizes 4n are sufficient for cofinality. -/
def CofinalReduced (c : Code) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ReducedTest c n

theorem late_of_reduced {c : Code} (h : Basic c) (r : CofinalReduced c) : Late c := by
  intro M
  obtain ⟨n, hn, hr⟩ := r (max M 8)
  have he : 8 ≤ n := (max_le_iff.mp hn).2
  refine ⟨4*n, by omega, ?_⟩
  rcases h with rfl | ⟨D, rfl⟩
  · exact (zeta_reduced n he).mpr hr
  · exact (character_reduced D n he).mpr hr

theorem stage01_of_reduced {F : RHFamilyData} (P : Providers F)
    (low : ∀ k, Basic (full P k) → CofinalReduced (full P k))
    (other : ∀ k, ¬ Basic (full P k) → Late (full P k)) :
    Stage01 (full P) := by
  intro k
  by_cases h : Basic (full P k)
  · exact late_of_reduced h (low k h)
  · exact other k h

end URHConditional.Pivot

#print axioms URHConditional.Pivot.split_high
#print axioms URHConditional.Pivot.zeta_reduced
#print axioms URHConditional.Pivot.character_reduced
#print axioms URHConditional.Pivot.stage01_of_reduced
