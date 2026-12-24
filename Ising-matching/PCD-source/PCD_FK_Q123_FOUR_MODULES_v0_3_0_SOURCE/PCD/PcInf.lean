import Mathlib

/-!
# 1. Physical critical point p_c_inf and exact finite FK sums

The integer parameters are d (lattice dimension) and q (cluster weight).
The physical infinite-volume probability theta must be obtained from a genuine
wired FK measure. This module does not construct that infinite-volume measure.
FiniteFK is an explicit interface for finite graph configuration enumeration;
instantiating it by an actual nearest-neighbor box is separate work.
No numerical critical threshold is part of this module.
-/

namespace PCD.FK

noncomputable section

/-- Finite edge configurations and the two combinatorial FK statistics.
The intended instance has configurations A subset of E([-R,R]^d), with
`clusters` the wired connected-component count and `hitsBoundary` the
origin-to-boundary open-connection event. -/
structure FiniteFK (α : Type*) where
  configurations : ℕ → ℕ → Finset α
  clusters : ℕ → ℕ → α → ℕ
  openEdges : ℕ → ℕ → α → ℕ
  hitsBoundary : ℕ → ℕ → α → Prop

/-- Term q^k(A) v^|A|. -/
def fkWeight {α : Type*} (B : FiniteFK α)
    (d R q : ℕ) (v : ℝ) (A : α) : ℝ :=
  (q : ℝ) ^ (B.clusters d R A) * v ^ (B.openEdges d R A)

/-- Exact finite wired random-cluster partition sum Z_R,d,q(v). -/
def partition {α : Type*} (B : FiniteFK α)
    (d R q : ℕ) (v : ℝ) : ℝ :=
  (B.configurations d R).sum (fkWeight B d R q v)

/-- Exact finite connectivity polynomial C_R,d,q(v). -/
def connection {α : Type*} (B : FiniteFK α)
    (d R q : ℕ) (v : ℝ) : ℝ := by
  classical
  exact (B.configurations d R).sum (fun A =>
    if B.hitsBoundary d R A then fkWeight B d R q v A else 0)

/-- Integer-coefficient partition polynomial before evaluation. -/
def partitionPolynomial {α : Type*} (B : FiniteFK α)
    (d R q : ℕ) : Polynomial ℤ :=
  (B.configurations d R).sum (fun A =>
    Polynomial.C ((q : ℤ) ^ (B.clusters d R A)) *
    Polynomial.X ^ (B.openEdges d R A))

/-- Integer-coefficient selected-connection polynomial. -/
def connectionPolynomial {α : Type*} (B : FiniteFK α)
    (d R q : ℕ) : Polynomial ℤ := by
  classical
  exact (B.configurations d R).sum (fun A =>
    if B.hitsBoundary d R A then
      Polynomial.C ((q : ℤ) ^ (B.clusters d R A)) *
        Polynomial.X ^ (B.openEdges d R A)
    else 0)

/-- FK connection probability in the probability coordinate p. -/
def oneArm {α : Type*} (B : FiniteFK α)
    (d R q : ℕ) (p : ℝ) : ℝ :=
  connection B d R q (p / (1 - p)) /
    partition B d R q (p / (1 - p))

/-- The actual wired infinite-volume one-arm probability, once constructed. -/
structure InfiniteFK where
  theta : ℕ → ℕ → ℝ → ℝ

/-- Set of p in [0,1] with infinite wired cluster probability > 0. -/
def physicalCriticalSet (I : InfiniteFK) (d q : ℕ) : Set ℝ :=
  {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ 0 < I.theta d q p}

/-- Physical critical point: infimum of the positive-percolation set.
Meaningful for d >= 2, q >= 1 with I.theta instantiated by the actual
infinite-volume random-cluster law. -/
def pcInf (I : InfiniteFK) (d q : ℕ) : ℝ :=
  sInf (physicalCriticalSet I d q)

end
end PCD.FK
