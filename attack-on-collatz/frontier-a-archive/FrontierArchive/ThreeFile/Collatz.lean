import FrontierArchive.Profile.FocusedImports

/-!
# Ordinary Collatz problem

This is the public problem file.  It contains only the ordinary Collatz map,
finite iteration, the reachability predicate, and the conjecture itself.
It imports no Frontier-A, restart, density, Mazur, or certificate machinery.
-/

namespace CollatzProblem

/-- The ordinary, unaccelerated Collatz map. -/
def C (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Apply `f` exactly `k` times. -/
def iterate (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => iterate f k (f n)

/-- The ordinary Collatz orbit of `n` reaches `1`. -/
def ReachesOne (n : ℕ) : Prop :=
  ∃ k : ℕ, iterate C k n = 1

/-- The ordinary Collatz conjecture. -/
def Collatz : Prop :=
  ∀ n : ℕ, 0 < n → ReachesOne n

@[simp] theorem iterate_zero (f : ℕ → ℕ) (n : ℕ) :
    iterate f 0 n = n := rfl

theorem iterate_succ_first (f : ℕ → ℕ) (k n : ℕ) :
    iterate f (k + 1) n = iterate f k (f n) := rfl

theorem iterate_add (f : ℕ → ℕ) (a b n : ℕ) :
    iterate f (a + b) n = iterate f b (iterate f a n) := by
  induction a generalizing n with
  | zero => simp [iterate]
  | succ a ih =>
      simpa only [Nat.succ_add, iterate] using ih (f n)

end CollatzProblem
