import PNorm.SCBAnalysis.Spine.Foundation

noncomputable section
set_option autoImplicit false

namespace PNorm.SCBAnalysis

/-- The contribution of a single code in (1). The exponent is w+1
because code zero receives mass 1/2. -/
def codeMass (Correct : ℕ → Prop) (w : ℕ) : ℝ := by
  classical
  exact if Correct w then (1 / 2 : ℝ) ^ (w + 1) else 0

/-- The series side of (1). Identification with the stage density
requires the arithmetic receiver theorem for the chosen coding. -/
def alpha (Correct : ℕ → Prop) : ℝ :=
  ∑' w : ℕ, codeMass Correct w

theorem codeMass_nonneg (Correct : ℕ → Prop) (w : ℕ) :
    0 ≤ codeMass Correct w := by
  classical
  by_cases hw : Correct w
  · simp only [codeMass, if_pos hw]
    positivity
  · simp [codeMass, hw]

theorem summable_codeMass (Correct : ℕ → Prop) :
    Summable (codeMass Correct) := by
  classical
  have hg : Summable (fun w : ℕ => (1 / 2 : ℝ) ^ w) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (codeMass_nonneg Correct) ?_ hg
  intro w
  change codeMass Correct w ≤ (1 / 2 : ℝ) ^ w
  by_cases hw : Correct w
  · simp only [codeMass, if_pos hw, pow_succ]
    have hn : 0 ≤ (1 / 2 : ℝ) ^ w := by positivity
    linarith
  · simp only [codeMass, if_neg hw]
    positivity

theorem codeMass_le_alpha (Correct : ℕ → Prop) (w : ℕ) :
    codeMass Correct w ≤ alpha Correct :=
  (summable_codeMass Correct).le_tsum w (fun j _ => codeMass_nonneg Correct j)

theorem alpha_pos_of_correct {Correct : ℕ → Prop} {w : ℕ} (hw : Correct w) :
    0 < alpha Correct := by
  classical
  apply lt_of_lt_of_le _ (codeMass_le_alpha Correct w)
  simp only [codeMass, if_pos hw]
  positivity

theorem alpha_eq_zero_iff (Correct : ℕ → Prop) :
    alpha Correct = 0 ↔ ¬ ∃ w, Correct w := by
  classical
  constructor
  · rintro hzero ⟨w, hw⟩
    exact (ne_of_gt (alpha_pos_of_correct hw)) hzero
  · intro hn
    have hz : ∀ w, ¬ Correct w := fun w hw => hn ⟨w, hw⟩
    simp [alpha, codeMass, hz]

/-- At the given budget, every listed selector fails on this first word.
The exclusion ranges over every possible output z, including z ≠ y. -/
def Miss (V : ℕ → ℕ → Prop) (answers : ℕ → ℕ → ℕ → Prop)
    (d x y : ℕ) : Prop :=
  V x y ∧ ∀ j ≤ 2 ^ d, ∀ z, answers j x z → ¬ V x z

/-- A fixed selector finds some valid answer on each affirmative row. -/
def Solves (V : ℕ → ℕ → Prop) (answers : ℕ → ℕ → ℕ → Prop)
    (j : ℕ) : Prop :=
  ∀ x y, V x y → ∃ z, answers j x z ∧ V x z

private theorem index_lt_budget (d : ℕ) : d < 2 ^ d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [pow_succ]
    omega

theorem no_solver_of_misses {V : ℕ → ℕ → Prop}
    {answers : ℕ → ℕ → ℕ → Prop}
    (h : ∀ D : ℕ, ∃ d ≥ D, ∃ x y, Miss V answers d x y) :
    ¬ ∃ j, Solves V answers j := by
  rintro ⟨j, hj⟩
  obtain ⟨d, hd, x, y, hxy, hmiss⟩ := h j
  obtain ⟨z, hz, hv⟩ := hj x y hxy
  exact hmiss j (le_trans hd (le_of_lt (index_lt_budget d))) z hz hv

/-- The decision-to-search implication is an explicit input. -/
theorem alpha_eq_zero_of_misses {Correct : ℕ → Prop}
    {V : ℕ → ℕ → Prop} {answers : ℕ → ℕ → ℕ → Prop}
    (compile : ∀ w, Correct w → ∃ j, Solves V answers j)
    (h : ∀ D : ℕ, ∃ d ≥ D, ∃ x y, Miss V answers d x y) :
    alpha Correct = 0 := by
  apply (alpha_eq_zero_iff Correct).2
  rintro ⟨w, hw⟩
  exact no_solver_of_misses h (compile w hw)

end PNorm.SCBAnalysis

end
