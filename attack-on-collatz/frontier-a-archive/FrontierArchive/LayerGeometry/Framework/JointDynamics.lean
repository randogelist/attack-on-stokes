import FrontierArchive.LayerGeometry.Framework.BasicDynamics

/-!
# One ordinary Collatz dynamics for the joint package

All declarations below are proved from the supplied arithmetic definitions.
No research assumption and no new axiom is introduced. This file has not
been run through a Lean compiler in the current workspace.
-/

namespace JointCollatz

abbrev step := PoincareSecond.ordinaryCollatz
abbrev iter := PoincareSecond.iterateMap step
abbrev Reaches := PoincareSecond.OrdinaryReachesOne

def Collatz : Prop := ∀ n : ℕ, 0 < n → Reaches n

@[simp] theorem iter_zero (n : ℕ) : iter 0 n = n := rfl

theorem iter_succ_first (k n : ℕ) :
    iter (k + 1) n = iter k (step n) := rfl

theorem iter_succ_last (k n : ℕ) :
    iter (k + 1) n = step (iter k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      change iter (k + 1) (step n) = step (iter k (step n))
      exact ih (step n)

theorem iter_add (a b n : ℕ) :
    iter (a + b) n = iter b (iter a n) :=
  PoincareSecond.iterateMap_add step a b n

theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by
  by_cases hp : n % 2 = 0
  · simp only [step, PoincareSecond.ordinaryCollatz, if_pos hp]
    omega
  · simp only [step, PoincareSecond.ordinaryCollatz, if_neg hp]
    omega

theorem iter_pos (k : ℕ) {n : ℕ} (hn : 0 < n) : 0 < iter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
      rw [iter_succ_first]
      exact ih (n := step n) (step_pos hn)

theorem reaches_one : Reaches 1 := ⟨0, rfl⟩

/-- The target cycle is handled explicitly in the forward implication. -/
theorem reaches_step_iff (n : ℕ) : Reaches (step n) ↔ Reaches n := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    exact hk
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
        have hn : n = 1 := hk
        subst n
        refine ⟨2, ?_⟩
        norm_num [step, PoincareSecond.ordinaryCollatz,
          PoincareSecond.iterateMap]
    | succ k =>
        exact ⟨k, hk⟩

theorem reaches_iter_iff (k n : ℕ) :
    Reaches (iter k n) ↔ Reaches n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      rw [iter_succ_first]
      exact (ih (step n)).trans (reaches_step_iff n)

theorem reaches_of_iter_eq {k n m : ℕ}
    (hiter : iter k n = m) (hm : Reaches m) : Reaches n := by
  apply (reaches_iter_iff k n).mp
  rw [hiter]
  exact hm

theorem reaches_iff_of_iter_eq {a b n m : ℕ}
    (hjoin : iter a n = iter b m) : Reaches n ↔ Reaches m := by
  calc
    Reaches n ↔ Reaches (iter a n) := (reaches_iter_iff a n).symm
    _ ↔ Reaches (iter b m) := by rw [hjoin]
    _ ↔ Reaches m := reaches_iter_iff b m

end JointCollatz
