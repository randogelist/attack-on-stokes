-- Adapted from Rahil Banthia, copyright 2026, Apache-2.0.
-- Lean 4.33 extraction with local namespaces. See THIRD_PARTY/BitwiseAP.txt.
-- Local change for Lean 4.33. Share gap_step with the independent moment estimates.
module

public import BitwiseAP.Coupling.Credit
public import BitwiseAP.Coupling.Fees
public import BitwiseAP.Coupling.ShortPair

/-!
# Two paths reading the same independent fair bits

The pair records the physical state and odd count on each path.
The common real coordinate is used only to bound the offsets.
-/

@[expose] public section
namespace BitwiseAP.Fuse.Couple
open Finset Linear Steering

def gap (p q : Pt) : ℕ := Nat.dist p.1 q.1

lemma gap_step (p q : Pt) (b : ℕ) :
    gap (adv b p) (adv b q) ≤ gap p q + 1 ∧ gap p q ≤ gap (adv b p) (adv b q) + 1 := by
  unfold gap Nat.dist
  rw [adv_level,adv_level]
  omega

noncomputable def size (x : ℝ) (p q : Pt) :=
  Real.sqrt (v x p) + Real.sqrt (v x q)

def clock (p q : Pt) : ℕ :=
  if p.1 ≤ q.1 then hld (gap p q) (offset (gap p q) p q)
  else hld (gap p q) (offset (gap p q) q p)

noncomputable def survive (n : ℕ) (p q : Pt) : ℝ :=
  (∑ r ∈ range (2^n), if walk n r p = walk n r q then (0 : ℝ) else 1) / 2^n

def trial : ℕ := 128 * 40

noncomputable def future (p q : Pt) := ∑ n ∈ range trial, survive n p q

noncomputable def disc (i : ℕ) : ℝ := (0.99 : ℝ)^i

noncomputable def price (M i : ℕ) : ℝ := 1 + 4 * (M:ℝ) * disc i

structure Curve (M : ℕ) (f : ℕ → ℝ) : Prop where
  bottom : f 0 = 0
  low : ∀ j : ℕ, (M:ℝ) * j ≤ f j
  up : ∀ j : ℕ, f j ≤ 2^23 * (M:ℝ) * j
  down : ∀ j : ℕ, 0 < j → j < M →
    f (j-1) + price M (j-1) * fee (j-1) +
    (f (j+1) + price M (j+1) * fee (j+1)) + 2 * price M j ≤ 2 * f j

noncomputable def score (M : ℕ) (f : ℕ → ℝ) (p q : Pt) :=
  f (gap p q) + price M (gap p q) * clock p q

noncomputable def cost (M : ℕ) (f : ℕ → ℝ) (x : ℝ) (p q : Pt) :=
  score M f p q + M * disc (gap p q) * size x p q +
    2^(trial+26) * (M:ℝ) * future p q

lemma disc_pos (i : ℕ) : 0 < disc i := by unfold disc; positivity

lemma disc_le (i : ℕ) : disc i ≤ 1 := by unfold disc; exact pow_le_one₀ (by norm_num) (by norm_num)

lemma disc_succ (i : ℕ) : disc (i+1) = disc i * 0.99 := pow_succ _ _

lemma price_nonneg (M i : ℕ) : 0 ≤ price M i := by
  have := disc_pos i
  unfold price
  positivity

lemma size_nonneg (x : ℝ) (p q : Pt) : 0 ≤ size x p q :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

lemma clock_zero {p q : Pt} (he : gap p q = 0) : clock p q = 0 := by
  simp [clock, he, hld]

lemma clock_le (p q : Pt) : clock p q ≤ fee (gap p q) := by
  by_cases he : gap p q = 0
  · rw [clock_zero he]
    exact Nat.zero_le _
  unfold clock
  split <;> exact holding.bound (Nat.pos_of_ne_zero he) _

end BitwiseAP.Fuse.Couple
end
