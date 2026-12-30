import FrontierArchive.Crown.CrownClock
import FrontierArchive.Crown.Routing

/-!
CROWN packet data instantiated in the actual discounted Green theorem.

Each source has its own packet parameters.  The theorem derives the actual
shortcut route from the two CROWN arithmetic identities and the initial
dyadic factor; a route is not an additional theorem hypothesis.
-/

namespace CollatzHalfHeight

theorem CROWN_PACKET_TARGET_SET_BOUND
    (s A : Finset ℕ) (c a h t x pi : ℕ → ℕ)
    (hPositive : ∀ n ∈ s, 0 < n)
    (hTargets : ∀ m ∈ A, 0 < m)
    (hLanding : ∀ n ∈ s, pi n ∈ A)
    (hCoefficient : ∀ n ∈ s, 0 < c n)
    (hSource : ∀ n ∈ s, n = 2 ^ h n * x n)
    (hDiagonal : ∀ n ∈ s, x n + 1 = c n * 2 ^ a n)
    (hBoundary : ∀ n ∈ s, c n * 3 ^ a n = 2 ^ t n * pi n + 1) :
    (∑ n ∈ s,
      (1 / 2 : ℝ) ^ (h n + a n + t n) *
        Real.sqrt (n : ℝ) / Real.sqrt (pi n : ℝ)) ≤
      84 * (A.card : ℝ) := by
  have hClock : ∀ n ∈ s, iter (h n + a n + t n) n = pi n := by
    intro n hn
    calc
      iter (h n + a n + t n) n =
          iter (h n + a n + t n) (2 ^ h n * x n) :=
        congrArg (iter (h n + a n + t n)) (hSource n hn)
      _ = pi n := CROWN_PACKET_CLOCK
        (c n) (a n) (h n) (t n) (x n) (pi n)
        (hCoefficient n hn) (hDiagonal n hn) (hBoundary n hn)
  exact ROUTED_TARGET_SET_BOUND s A (fun n => h n + a n + t n) pi
    hPositive hTargets hLanding hClock

end CollatzHalfHeight
