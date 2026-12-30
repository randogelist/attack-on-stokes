import FrontierArchive.Imports

/-!
# Minimal ordinary Collatz dynamics

This file deliberately contains no rank function, no termination criterion,
and no research hypothesis.  It provides only the ordinary Collatz map,
finite iteration, reachability of 1, and the elementary iteration-addition
identity used by the dagger/restart construction.
-/

namespace PoincareSecond

/-- Finite iteration with the first step exposed by recursion. -/
def iterateMap (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => iterateMap f k (f n)

/-- The ordinary, unaccelerated Collatz map. -/
def ordinaryCollatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The ordinary Collatz orbit of `n` reaches `1`. -/
def OrdinaryReachesOne (n : ℕ) : Prop :=
  ∃ k : ℕ, iterateMap ordinaryCollatz k n = 1

/-- Split a finite iteration into a prefix and suffix. -/
theorem iterateMap_add (f : ℕ → ℕ) (a b n : ℕ) :
    iterateMap f (a + b) n = iterateMap f b (iterateMap f a n) := by
  induction a generalizing n with
  | zero => simp [iterateMap]
  | succ a ih =>
      simpa only [Nat.succ_add, iterateMap] using ih (f n)

end PoincareSecond
