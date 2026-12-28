import CollatzNaturalClock.Spine.Imports

namespace CollatzNaturalClock

set_option autoImplicit false
set_option maxHeartbeats 800000

def step (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

def ord (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j + 1 => step (ord n j)

def First (n t : ℕ) : Prop :=
  ord n t = 1 ∧ ∀ j : ℕ, j < t → ord n j ≠ 1

def Pass (n t : ℕ) : Prop :=
  First n t ∧ ∀ j : ℕ, 0 < j → j ≤ t → 4 ^ j * ord n j ^ 3 < 3 ^ j * n ^ 3

def Good (n : ℕ) : Prop := ∃ t, Pass n t

def shell (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun n => N ≤ 2 * n)

noncomputable def selected (N : ℕ) : Finset ℕ := by
  classical
  exact (shell N).filter Good

noncomputable def count (N : ℕ) : ℕ := (selected N).card

def L (N : ℕ) : ℕ := Nat.log 2 N

def shortcut (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def site (n : ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 => shortcut (site n i)

def oddCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => oddCount n i + site n i % 2

def Ballot (n k : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ k → 2 * oddCount n i < i

def IntTarget : Prop :=
  ∃ K N₀ : ℕ, 1 ≤ K ∧ 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    N ^ 2 ≤ K * L N * count N ^ 2 ∧ L N * count N ^ 2 ≤ K * N ^ 2

noncomputable def g₀ : ℝ := 3 / Real.log (4 / 3)

def RealPass (n t : ℕ) : Prop :=
  First n t ∧ ∀ j : ℕ, 0 < j → j ≤ t →
    (ord n j : ℝ) < (n : ℝ) * Real.exp (-(j : ℝ) / g₀)

noncomputable def realCount (N : ℕ) : ℕ := by
  classical
  exact ((shell N).filter (fun n => ∃ t, RealPass n t)).card

def RealTarget : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    c₁ * N / Real.sqrt (Real.log N) ≤ (realCount N : ℝ) ∧
    (realCount N : ℝ) ≤ c₂ * N / Real.sqrt (Real.log N)

theorem mem_selected {n N : ℕ} :
    n ∈ selected N ↔ (n < N ∧ N ≤ 2 * n) ∧ Good n := by
  classical
  simp only [selected, shell, Finset.mem_filter, Finset.mem_range]

end CollatzNaturalClock
