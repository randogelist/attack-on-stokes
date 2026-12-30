import FrontierArchive.Profile.FocusedImports

/-! Ordinary map and iteration only. Extracted unchanged from the inherited
RankToCollatz module. No rank function or rank hypothesis occurs here. -/

namespace PoincareSecond

/-- Finite iteration, with a recursion convenient for prefixing one step. -/
def iterateMap (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => iterateMap f k (f n)

/-- The ordinary, unaccelerated Collatz map. -/
def ordinaryCollatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The ordinary Collatz orbit reaches `1` after finitely many steps. -/
def OrdinaryReachesOne (n : ℕ) : Prop :=
  ∃ k : ℕ, iterateMap ordinaryCollatz k n = 1

/-- Split a finite iteration into a prefix and a suffix. -/
theorem iterateMap_add (f : ℕ → ℕ) (a b n : ℕ) :
    iterateMap f (a + b) n = iterateMap f b (iterateMap f a n) := by
  induction a generalizing n with
  | zero =>
      simp [iterateMap]
  | succ a ih =>
      simpa only [Nat.succ_add, iterateMap] using ih (f n)

end PoincareSecond
