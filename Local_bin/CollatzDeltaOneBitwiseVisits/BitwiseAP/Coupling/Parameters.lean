-- Adapted from Rahil Banthia, copyright 2026, Apache-2.0.
-- Lean 4.33 extraction with local namespaces. See THIRD_PARTY/BitwiseAP.txt.
-- Local change for Lean 4.33. Load padicValNat here, where the coupling needs it.
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import BitwiseAP.Coupling.Mass
public import BitwiseAP.Coupling.Extremes
public import BitwiseAP.Coupling.Holding
public import BitwiseAP.Coupling.Ties

@[expose] public section

namespace BitwiseAP.Fuse.Linear
open Finset

def fee (i : ℕ) := 4 + padicValNat 2 i

structure Holding (h : ℕ → ℤ → ℕ) : Prop where
  bound : ∀ {k : ℕ}, 0 < k → ∀ d : ℤ, h k d ≤ fee k
  odd : ∀ {k : ℕ}, 0 < k → ∀ {d : ℤ}, d%2=1 → h k d = 0
  mean : ∀ {k : ℕ}, 0 < k → ∀ {d u w : ℤ},
    2*u=d → 2*w=3*d+1-3^k → h k u+h k w+2 = 2*h k d

def walk : ℕ → ℕ → Pt → Pt
  | 0, _, p => p
  | n+1, r, p => walk n (r/2) (adv (r%2) p)

def Can (a : ℕ) (p q : Pt) : Prop :=
  ∃ r : ℕ, r < 2^(128*a) ∧ walk (128*a) r p = walk (128*a) r q

def PairBound : Prop :=
  ∀ {a : ℕ}, 0 < a → ∀ {x : ℝ} {p q : Pt}, p.1/a=q.1/a →
    0 ≤ v x p → v x p ≤ 2^(2*a) → 0 ≤ v x q → v x q ≤ 2^(2*a) → Can a p q

end BitwiseAP.Fuse.Linear
end
