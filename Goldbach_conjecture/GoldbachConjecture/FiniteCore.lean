import Mathlib

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace GoldbachConjecture.FiniteCore

def HasPrimePair (N : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N

def StrongGoldbach : Prop :=
  ∀ N : ℕ, 4 ≤ N → 2 ∣ N → HasPrimePair N

/-- Ordered prime pairs, including the diagonal exactly once. -/
def weightedCount (N : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ (Finset.range N).filter
    (fun p => p.Prime ∧ (N - p).Prime),
      Real.log (p : ℝ) * Real.log ((N - p : ℕ) : ℝ)

def diagonal (N : ℕ) : ℝ := by
  classical
  exact if (N / 2).Prime then (Real.log ((N / 2 : ℕ) : ℝ)) ^ 2 else 0

def characterSum {N : ℕ} (χ : DirichletCharacter ℂ N) : ℂ := by
  classical
  exact ∑ p ∈ (Finset.range N).filter Nat.Prime,
    χ (p : ZMod N) * (Real.log (p : ℝ) : ℂ)

def evenEnergy (N : ℕ) [NeZero N] : ℝ := by
  classical
  exact ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).filter
    (fun χ => χ.Even), ‖characterSum χ‖ ^ 2

def oddEnergy (N : ℕ) [NeZero N] : ℝ := by
  classical
  exact ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).filter
    (fun χ => χ.Odd), ‖characterSum χ‖ ^ 2

def parityGap (N : ℕ) [NeZero N] : ℝ :=
  evenEnergy N + (N.totient : ℝ) * diagonal N - oddEnergy N

def ParityEnergyIdentity : Prop :=
  ∀ (N : ℕ) [NeZero N], 4 ≤ N → 2 ∣ N →
    evenEnergy N - oddEnergy N =
      (N.totient : ℝ) * (weightedCount N - diagonal N)

theorem pair_of_weightedCount_pos {N : ℕ} (h : 0 < weightedCount N) :
    HasPrimePair N := by
  classical
  by_contra hn
  have hz : weightedCount N = 0 := by
    unfold weightedCount
    apply Finset.sum_eq_zero
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hr, hprime, hcomp⟩
    have hpN := Finset.mem_range.mp hr
    exact False.elim (hn ⟨p, N - p, hprime, hcomp, by omega⟩)
  linarith

end GoldbachConjecture.FiniteCore
