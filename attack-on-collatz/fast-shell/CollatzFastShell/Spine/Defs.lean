import CollatzFastShell.Spine.Imports

namespace CollatzFastShell

noncomputable section

def C (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3*n+1

def walk (n i : ℕ) : ℕ := (C^[i]) n

def odds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => n % 2 + odds (C n) i

def Λ : ℝ := (5/2 : ℝ) * Real.log 2 - Real.log 3
def rate : ℝ := (7/2 : ℝ) / Λ

def scale (x : ℝ) : ℝ := x ^ (17/20 : ℝ)

def Hit (n t : ℕ) : Prop :=
  walk n t = 1 ∧ ∀ i : ℕ, i < t → walk n i ≠ 1

def Clocks (n t : ℕ) : Prop :=
  (odds n t : ℝ) ≤ Real.log n / Λ ∧
  (t : ℝ) ≤ rate * Real.log n ∧
  (2 ≤ n → (odds n t : ℝ) ≤ (Real.log n - (55/100 : ℝ)*Real.log 2) / Λ ∧
    (t : ℝ)+1 ≤ rate * Real.log n) ∧
  ∀ b : ℝ, 1 ≤ b → b ≤ n → ∃ i : ℕ, i ≤ t ∧ (walk n i : ℝ) ≤ b ∧
    (i : ℝ) ≤ rate * Real.log ((n : ℝ)/b) + 31

def Safe (N n : ℕ) : Prop :=
  0 < n ∧ ∃ t : ℕ, Hit n t ∧ Clocks n t ∧ ∀ i : ℕ, i ≤ t → walk n i < N

def Strict (n : ℕ) : Prop :=
  0 < n ∧ ∃ t : ℕ, Hit n t ∧ Clocks n t ∧ ∀ i : ℕ, 0 < i → i ≤ t → walk n i < n

def ShellSpec (N : ℕ) (S : Finset ℕ) : Prop :=
  scale N / 128 < (S.card : ℝ) ∧
    ∀ n ∈ S, N ≤ 2*n ∧ n < N ∧ Safe N n

def StrictSpec (N : ℕ) (S : Finset ℕ) : Prop :=
  scale N / 231 < (S.card : ℝ) ∧
    ∀ n ∈ S, N ≤ 2*n ∧ n < N ∧ Strict n

def Shell (N : ℕ) : Prop :=
  ∃ S : Finset ℕ, scale N / 128 < (S.card : ℝ) ∧
    ∀ n ∈ S, N ≤ 2*n ∧ n < N ∧ Safe N n

def StrictShell (N : ℕ) : Prop :=
  ∃ S : Finset ℕ, scale N / 231 < (S.card : ℝ) ∧
    ∀ n ∈ S, N ≤ 2*n ∧ n < N ∧ Strict n

def Cumulative (N : ℕ) : Prop :=
  (∃ S : Finset ℕ, scale N / 57 < (S.card : ℝ) ∧
    ∀ n ∈ S, n < N ∧ Safe N n) ∧
  (∃ S : Finset ℕ, scale N / 103 < (S.card : ℝ) ∧
    ∀ n ∈ S, n < N ∧ Strict n)

end

end CollatzFastShell
