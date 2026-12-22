import URHPivot.Spine.Words

/-!
Comparison between rows with fixed biases. The inequalities in Dominates are
explicit hypotheses. The analysis of local Euler factors is in the paper note.
-/
set_option autoImplicit false

namespace URHConditional.Pivot

def leading (c : Code) (n m : ℕ) : MatQ m := fun i j => grid c n i.val j.val

theorem leading_nonneg {c : Code} {n m : ℕ} (p : Pass c n) (hm : m ≤ n)
    (v : Fin m → ℚ) : 0 ≤ form (leading c n m) v := by
  obtain ⟨_, L, D, _, _, hd, he⟩ := p
  let e (i : Fin m) : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
  let R : Fin m → Fin n → ℚ := fun i k => L (e i) k
  have h (i j : Fin m) : leading c n m i j = ∑ k, D k * R i k * R j k :=
    he (e i) (e j)
  rw [form_gram (leading c n m) R D h v]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hd k).le (sq_nonneg _)

def Late (c : Code) : Prop := ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ Pass c m

/-- The two-coordinate obstruction has the same direction at every size. -/
def pair : Fin 2 → ℚ := extend 1 (extend (-2) 0)

theorem pair_form (c : Code) (m : ℕ) (hm : 0 < m) :
    form (leading c m 2) pair =
      (121 * (word c m 1 : ℚ) + 2145 * (m : ℚ)^2 - 65 * (word c m 0 : ℚ)) /
      (429 * (m : ℚ)^4) := by
  have hm' : 0 < (m : ℚ) := by exact_mod_cast hm
  have p0 : pair 0 = 1 := rfl
  have p1 : pair 1 = -2 := rfl
  have i0 : (0 : Fin 2).val = 0 := rfl
  have i1 : (1 : Fin 2).val = 1 := rfl
  simp only [form, leading, Fin.sum_univ_two, p0, p1, i0, i1]
  norm_num [grid, sample]
  field_simp [hm'.ne'] <;> ring

theorem pair_necessary {c : Code} {m : ℕ} (hm : 2 ≤ m) (hp : Pass c m) :
    65 * word c m 0 ≤ 121 * word c m 1 + 2145 * (m : ℤ)^2 := by
  have h := leading_nonneg hp hm pair
  rw [pair_form c m hp.1] at h
  have pm : 0 < (m : ℚ) := by exact_mod_cast hp.1
  have hd : 0 < 429 * (m : ℚ)^4 := by positivity
  have hh := (le_div_iff₀ hd).mp h
  rw [zero_mul] at hh
  exact_mod_cast (sub_nonneg.mp hh)

theorem reject_late {c : Code} (B : ℕ) (bad : ∀ m : ℕ, B ≤ m →
    121 * word c m 1 + 2145 * (m : ℤ)^2 < 65 * word c m 0) : ¬ Late c := by
  intro late
  obtain ⟨m, hm, hp⟩ := late (max 2 B)
  exact (not_lt_of_ge (pair_necessary (le_trans (le_max_left _ _) hm) hp))
    (bad m (le_trans (le_max_right _ _) hm))

def Dominates (src dst : Code) (first : ℕ) : Prop :=
  ∀ m n : ℕ, first ≤ m → 0 < m → 2*m ≤ n →
    ∀ v : Fin m → ℚ, v ≠ 0 →
      form (leading src n m) v < form (matrix dst m) v

theorem pass_of_domination {src dst : Code} {first : ℕ}
    (cmp : Dominates src dst first) (source : Late src)
    (m : ℕ) (hm : first ≤ m) (hp : 0 < m) : Pass dst m := by
  obtain ⟨n, hn, pass⟩ := source (2*m)
  apply rationalElimination dst m hp
  intro v hv
  exact lt_of_le_of_lt (leading_nonneg pass (by omega : m ≤ n) v)
    (cmp m n hm hp hn v hv)

theorem late_of_domination {src dst : Code} {first : ℕ}
    (cmp : Dominates src dst first) (source : Late src) : Late dst := by
  intro M
  let m := M + first + 1
  have hM : M ≤ m := by dsimp [m]; omega
  have hf : first ≤ m := by dsimp [m]; omega
  exact ⟨m, hM, pass_of_domination cmp source m hf (Nat.succ_pos _)⟩

/-- Adding a finite Euler factor may use an existing arithmetic row as source. -/
theorem late_registry {C C' : ℕ → Code} (first : ℕ → ℕ)
    (cmp : ∀ r, Dominates (C r) (C' r) (first r)) (source : CX_PICK C) :
    CX_PICK C' :=
  fun r => late_of_domination (cmp r) (source r)

end URHConditional.Pivot
