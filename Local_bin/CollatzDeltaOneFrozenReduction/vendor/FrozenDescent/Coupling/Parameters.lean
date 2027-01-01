/- Adapted from Level.Descent.Coupling.Parameters by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.Bounds
public import FrozenDescent.Coupling.Histories

/-!
# Parameters for a uniform logarithmic merger theorem

The block length D obeys D ≤ 2^L. The smaller scale a is of order log L.
All estimates are uniform, including when L is small.
-/

@[expose] public section

namespace Fuse.Linear
open Finset

structure Scale (L a : ℕ) : Prop where
  pos : 0 < L
  one : 0 < a
  le : a ≤ L
  upper : L ≤ 2^(512*a)
  lower : a = 1 ∨ 2^(256*a) ≤ L

def fee (i : ℕ) := 4 + padicValNat 2 i

structure Holding (h : ℕ → ℤ → ℕ) : Prop where
  bound : ∀ {k : ℕ}, 0 < k → ∀ d : ℤ, h k d ≤ fee k
  odd : ∀ {k : ℕ}, 0 < k → ∀ {d : ℤ}, d%2=1 → h k d = 0
  mean : ∀ {k : ℕ}, 0 < k → ∀ {d u w : ℤ},
    2*u=d → 2*w=3*d+1-3^k → h k u+h k w+2 = 2*h k d

def cap (L : ℕ) := 2^100 * L

structure Potential (L a : ℕ) (f : ℕ → ℝ) : Prop where
  zero : f 0 = 0
  nonneg : ∀ i, 0 ≤ f i
  move : ∀ i : ℕ, 0 < i → i < cap L →
    0.55*(f (i-1)+fee (i-1)) + 0.45*(f (i+1)+fee (i+1)) + 1 ≤ f i
  inc : ∀ x y b : ℕ, x ≤ cap L → y ≤ cap L → y ≤ x+b →
    f y ≤ f x + 4096*((b:ℝ)+1024*a)

def walk : ℕ → ℕ → Pt → Pt
  | 0, _, p => p
  | n+1, r, p => walk n (r/2) (adv (r%2) p)

def Can (a : ℕ) (p q : Pt) : Prop :=
  ∃ r : ℕ, r < 2^(128*a) ∧ walk (128*a) r p = walk (128*a) r q

def PairBound : Prop :=
  ∀ {a : ℕ}, 0 < a → ∀ {x : ℝ} {p q : Pt}, p.1/a=q.1/a →
    0 ≤ v x p → v x p ≤ 2^(2*a) → 0 ≤ v x q → v x q ≤ 2^(2*a) → Can a p q

def Levels (A : SetP) (m : ℕ) : Prop := ∀ p ∈ A, p.1 ≤ m

def Thin (L a : ℕ) (A : SetP) (x : ℝ) : Prop :=
  Valid A x ∧ A.card ≤ 2^40*L ∧ A.card*a ≤ 2^52*L ∧
  width A ≤ 512*L ∧ mass A x ≤ 2^50*L

end Fuse.Linear

end
