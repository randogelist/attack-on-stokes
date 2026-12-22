import URHCXSpine.Spine.Arithmetic
import URHCXSpine.Spine.Transfer
import URHCXSpine.Spine.SplitLog

/-! Stages 1–3. The CX₂ assumption is the literal natural-number product
test. Its comparison with Euler coefficients is independent realization data. -/

set_option autoImplicit false
noncomputable section
namespace URHCXSpine

def DirichletMark (z : ℂ) : Prop :=
  ∃ (q : ℕ) (nq : NeZero q) (χ : DirichletCharacter ℂ q),
    letI : NeZero q := nq
    χ.LFunction z = 0

/-- A_j is the maximal abelian subfield of the Galois field E_j.
All positions, including the cofinal occurrence of each K, are fixed
before applying any zero law. The first pair is Q/Q. -/
structure Tower where
  data : TowerData
  first : FirstLevel data
  A : ℕ → Row
  E : ℕ → Row
  start : E 0 = A 0
  Field : Type
  zeta : Field → Row
  level : Field → ℕ
  abelian : ∀ j (z : ℂ), 0 < z.re → z.re < 1 → (A j).zeros z ≠ 0 → DirichletMark z
  persists : ∀ K (z : ℂ), 0 < z.re → z.re < 1 →
    (zeta K).zeros z ≤ (E (level K)).zeros z

namespace Tower

def base (T : Tower) (j : ℕ) : Row := (T.E j).times (T.A (j+1))
def nextRow (T : Tower) (j : ℕ) : Row := (T.E (j+1)).times (T.A j)

theorem discrepancy (T : Tower) (j : ℕ) (x : ℝ) :
    diff (T.base j) (T.nextRow j) x =
      diff (T.A (j+1)) (T.E (j+1)) x - diff (T.A j) (T.E j) x := by
  simp only [base, nextRow, diff, Row.mean_times]
  ring

/-- The error contains the higher prime powers and ramified terms.
The poles cancel between the two products. -/
structure Analysis (T : Tower) : Prop where
  pair : ∀ j, PairData (T.base j) (T.nextRow j)
  remainder : ∀ j, SplitRemainder (diff (T.base j) (T.nextRow j))
    (T.data.left j) (T.data.right j)

/-- A sufficient constructor using the explicit prime-only expansion. -/
theorem analysis_of_local (T : Tower)
    (pairs : ∀ j, PairData (T.base j) (T.nextRow j))
    (tails : ∀ j, LocalTail T.data j (diff (T.base j) (T.nextRow j))) :
    T.Analysis :=
  ⟨pairs, fun j => remainder_of_local (tails j)⟩

def Tail (T : Tower) : Prop :=
  ∀ j : ℕ, IntegerTest (T.data.left (j+1)) (T.data.right (j+1))

theorem split_CX_2 (T : Tower) : CX_2 T.data ↔ Cubic ∧ T.Tail := by
  constructor
  · intro test
    exact ⟨cubic_of_CX_2 T.first test, fun j => test (j+1)⟩
  · rintro ⟨cubic, tail⟩ j
    cases j with
    | zero => exact (first_iff_cubic T.first).mpr cubic
    | succ j => exact tail j

end Tower

theorem stage1 (T : Tower) (cx : CX_1) : ∀ j, (T.A j).Clear := by
  have dir := dirichlet_of_CX_1 cx
  intro j z hz
  by_contra bad
  have lo : 0 < z.re := lt_trans (by norm_num : (0 : ℝ) < 1/2) hz.1
  obtain ⟨q, nq, χ, zero⟩ := T.abelian j z lo hz.2 bad
  letI : NeZero q := nq
  exact (ne_of_gt hz.1) (dir q χ z lo hz.2 zero)

theorem step_field {T : Tower} {j : ℕ}
    (pair : PairData (T.base j) (T.nextRow j))
    (tail : SplitRemainder (diff (T.base j) (T.nextRow j)) (T.data.left j) (T.data.right j))
    (prior : (T.E j).Clear) (ab : (T.A (j+1)).Clear)
    (test : IntegerTest (T.data.left j) (T.data.right j)) : (T.E (j+1)).Clear := by
  have ref : (T.base j).Clear := Row.clear_times prior ab
  have result : (T.nextRow j).Clear := transfer ref pair (tower_signed tail test)
  exact Row.clear_left (B := T.E (j+1)) (F := T.A j) result

/-- First nonabelian field. No arithmetic test at a later level is used. -/
theorem stage2 (T : Tower)
    (pair : PairData (T.base 0) (T.nextRow 0))
    (remainder : SplitRemainder (diff (T.base 0) (T.nextRow 0))
      (T.data.left 0) (T.data.right 0))
    (old : ∀ j, (T.A j).Clear) (cubic : Cubic) : (T.E 1).Clear := by
  have start : (T.E 0).Clear := by rw [T.start]; exact old 0
  exact step_field (T := T) (j := 0) pair remainder start (old 1)
    ((first_iff_cubic T.first).mpr cubic)

/-- Keep the output of stage 2 as the base case of the actual recursion. -/
theorem tower_after_cubic (T : Tower) (a : T.Analysis) (ab : ∀ j, (T.A j).Clear)
    (first : (T.E 1).Clear) (tests : T.Tail) : ∀ j, (T.E (j+1)).Clear := by
  intro j
  induction j with
  | zero => exact first
  | succ j ih =>
    exact step_field (T := T) (j := j+1) (a.pair _) (a.remainder _)
      ih (ab _) (tests j)

theorem stage3 (T : Tower) (a : T.Analysis) (ab : ∀ j, (T.A j).Clear)
    (first : (T.E 1).Clear) (tests : T.Tail) : ∀ K, (T.zeta K).Clear := by
  have rows : ∀ j, (T.E j).Clear := by
    intro j
    cases j with
    | zero => rw [T.start]; exact ab 0
    | succ j => exact tower_after_cubic T a ab first tests j
  intro K z hz
  have lo : 0 < z.re := lt_trans (by norm_num : (0 : ℝ) < 1/2) hz.1
  have le := T.persists K z lo hz.2
  rw [rows (T.level K) z hz] at le
  exact Nat.eq_zero_of_le_zero le

/-- CX₁ and the single cubic inequality (C), with level-zero analytic data. -/
theorem first_cubic (T : Tower)
    (pair : PairData (T.base 0) (T.nextRow 0))
    (remainder : SplitRemainder (diff (T.base 0) (T.nextRow 0))
      (T.data.left 0) (T.data.right 0))
    (cx1 : CX_ARITHMETIC_CI_RUN) (cubic : Cubic) :
    (T.E 1).Clear :=
  stage2 T pair remainder (stage1 T cx1) cubic

end URHCXSpine
end
