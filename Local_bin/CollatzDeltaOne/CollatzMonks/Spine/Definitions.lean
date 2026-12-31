import Mathlib

namespace CollatzMonks
open Filter

def C (n : ℕ) := if n % 2 = 0 then n / 2 else 3*n+1

def Hit (n : ℕ) : Prop := ∃ t : ℕ, C^[t] n = 1

def Collatz : Prop := ∀ n : ℕ, 0 < n → Hit n

def P (j : ℕ) := 3*j+2

def SolvedAP : Prop := ∀ j : ℕ, Hit (P j)

noncomputable def A (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun i => Hit (i+1))).card

def CX_POS : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ Tendsto (fun N : ℕ => (A N : ℝ) / N) atTop (nhds δ)

def missed (T j : ℕ) : Bool :=
  !((List.range (T+1)).any (fun t => decide (C^[t] (P j) = 1)))

def B (T : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => B T n + (if missed T n then 1 else 0)

-- A counts eventual successes in [1,N]. B counts unresolved AP indices in [0,N).
def CX_ARITH : Prop :=
  ∀ k L : ℕ, ∃ m T : ℕ, L ≤ m ∧
    k * A (4^m) * B T (4^m) ≤ 4^m * m

end CollatzMonks
