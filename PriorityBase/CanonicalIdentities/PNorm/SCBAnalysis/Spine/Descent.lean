import PNorm.SCBAnalysis.Spine.Density

set_option autoImplicit false

namespace PNorm.SCBAnalysis

/-- Prefix p with r bits left to fill. The separate remaining width
preserves the meaning of leading zeros in a certificate. -/
def feasible (V : ℕ → ℕ → Prop) (x : ℕ) : ℕ → ℕ → Prop
  | 0, p => V x p
  | r + 1, p => feasible V x r (2 * p) ∨ feasible V x r (2 * p + 1)

/-- Ask about the zero child only, then append the selected bit. -/
def descend (ask : ℕ → ℕ → ℕ → Bool) (x : ℕ) : ℕ → ℕ → ℕ
  | 0, p => p
  | r + 1, p =>
    if ask x r (2 * p) = true then descend ask x r (2 * p)
    else descend ask x r (2 * p + 1)

/-- The prefix subtree consists of the half-open interval of completions. -/
theorem feasible_iff_interval (V : ℕ → ℕ → Prop) (x r p : ℕ) :
    feasible V x r p ↔
      ∃ y, V x y ∧ p * 2 ^ r ≤ y ∧ y < (p + 1) * 2 ^ r := by
  induction r generalizing p with
  | zero =>
    simp only [feasible, pow_zero, mul_one]
    constructor
    · intro hp
      exact ⟨p, hp, le_rfl, Nat.lt_succ_self p⟩
    · rintro ⟨y, hy, hlo, hhi⟩
      have heq : y = p := by omega
      exact heq ▸ hy
  | succ r ih =>
    rw [feasible, ih (2 * p), ih (2 * p + 1)]
    have hl : p * 2 ^ (r + 1) = 2 * p * 2 ^ r := by
      rw [pow_succ]
      ring
    have hu : (p + 1) * 2 ^ (r + 1) = (2 * p + 1 + 1) * 2 ^ r := by
      rw [pow_succ]
      ring
    rw [hl, hu]
    have h₀ : 2 * p * 2 ^ r ≤ (2 * p + 1) * 2 ^ r :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    have h₁ : (2 * p + 1) * 2 ^ r ≤ (2 * p + 1 + 1) * 2 ^ r :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    constructor
    · rintro (⟨y, hy, hlo, hhi⟩ | ⟨y, hy, hlo, hhi⟩)
      · exact ⟨y, hy, hlo, lt_of_lt_of_le hhi h₁⟩
      · exact ⟨y, hy, le_trans h₀ hlo, hhi⟩
    · rintro ⟨y, hy, hlo, hhi⟩
      by_cases hm : y < (2 * p + 1) * 2 ^ r
      · exact Or.inl ⟨y, hy, hlo, hm⟩
      · exact Or.inr ⟨y, hy, le_of_not_gt hm, hhi⟩

theorem feasible_root_of_lt {V : ℕ → ℕ → Prop} {x y r : ℕ}
    (hy : V x y) (hlt : y < 2 ^ r) : feasible V x r 0 := by
  apply (feasible_iff_interval V x r 0).2
  exact ⟨y, hy, by simp, by simpa using hlt⟩

theorem descend_valid {V : ℕ → ℕ → Prop} {ask : ℕ → ℕ → ℕ → Bool}
    (hask : ∀ x r p, ask x r p = true ↔ feasible V x r p)
    {x r p : ℕ} (h : feasible V x r p) :
    V x (descend ask x r p) := by
  induction r generalizing p with
  | zero => simpa only [descend, feasible] using h
  | succ r ih =>
    rw [feasible] at h
    rw [descend]
    by_cases hz : ask x r (2 * p) = true
    · rw [if_pos hz]
      apply ih
      exact (hask x r (2 * p)).1 hz
    · rw [if_neg hz]
      apply ih
      exact h.resolve_left (fun hleft => hz ((hask x r (2 * p)).2 hleft))

/-- The same selector index must realize the search on every row. -/
theorem solver_of_exact_questions {V : ℕ → ℕ → Prop}
    {answers : ℕ → ℕ → ℕ → Prop} {width : ℕ → ℕ}
    {ask : ℕ → ℕ → ℕ → Bool}
    (hroot : ∀ x y, V x y → feasible V x (width x) 0)
    (hask : ∀ x r p, ask x r p = true ↔ feasible V x r p)
    (hindex : ∃ j, ∀ x, answers j x (descend ask x (width x) 0)) :
    ∃ j, Solves V answers j := by
  obtain ⟨j, hj⟩ := hindex
  refine ⟨j, ?_⟩
  intro x y hxy
  exact ⟨_, hj x, descend_valid hask (hroot x y hxy)⟩

theorem solver_of_exact_questions_of_bound {V : ℕ → ℕ → Prop}
    {answers : ℕ → ℕ → ℕ → Prop} {width : ℕ → ℕ}
    {ask : ℕ → ℕ → ℕ → Bool}
    (hbound : ∀ x y, V x y → y < 2 ^ width x)
    (hask : ∀ x r p, ask x r p = true ↔ feasible V x r p)
    (hindex : ∃ j, ∀ x, answers j x (descend ask x (width x) 0)) :
    ∃ j, Solves V answers j :=
  solver_of_exact_questions (V := V) (answers := answers) (width := width) (ask := ask)
    (fun x y hxy => feasible_root_of_lt hxy (hbound x y hxy)) hask hindex

end PNorm.SCBAnalysis
