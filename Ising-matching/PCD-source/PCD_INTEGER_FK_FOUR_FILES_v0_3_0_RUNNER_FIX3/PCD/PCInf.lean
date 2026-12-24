import Mathlib

/-!
# 1. Physical threshold: actual finite wired FK configurations

Parameters are natural numbers; physical statements have d >= 2 and q >= 1.
The cube is encoded by coordinates 0,...,2R, with origin (R,...,R).
Each nearest-neighbor edge is counted ONCE, in its positive coordinate direction.
Wiring is implemented by connecting all boundary vertices for the purpose of
connectivity/component counting. These auxiliary wiring connections are NOT
counted as random edges in the configuration weight.

The physical order parameter is the infimum of finite wired one-arm probabilities.
Its interpretation as the usual infinite-volume wired probability uses the
standard FK domain-monotonicity/limit construction; that measure-theoretic
identification is not formalized in this source package.
-/

namespace PCD.IntegerFK

noncomputable section
open scoped BigOperators

/-- Nonnegative integer encoding; physical domain excludes d=0,1 and q=0. -/
def PhysicalDomain (d q : ℕ) : Prop := 2 ≤ d ∧ 1 ≤ q

abbrev Vertex (d R : ℕ) := Fin d → Fin (2 * R + 1)

/-- Translation of the centered lattice origin into nonnegative coordinates. -/
def origin (d R : ℕ) : Vertex d R :=
  fun _ => ⟨R, by omega⟩

def IsBoundary {d R : ℕ} (x : Vertex d R) : Prop :=
  ∃ i : Fin d, (x i).val = 0 ∨ (x i).val = 2 * R

/-- Positively oriented nearest-neighbor pair; this avoids double counting. -/
def ForwardNN {d R : ℕ} (x y : Vertex d R) : Prop :=
  ∃ i : Fin d,
    (y i).val = (x i).val + 1 ∧ ∀ j : Fin d, j ≠ i → y j = x j

abbrev Edge (d R : ℕ) :=
  {e : Vertex d R × Vertex d R // ForwardNN e.1 e.2}

noncomputable instance edgeFintype (d R : ℕ) : Fintype (Edge d R) := by
  classical
  exact Fintype.ofFinite _

abbrev Config (d R : ℕ) := Finset (Edge d R)

/-- Connectivity graph including deterministic boundary wiring. -/
def wiredGraph {d R : ℕ} (A : Config d R) : SimpleGraph (Vertex d R) where
  Adj x y := x ≠ y ∧
    ((IsBoundary x ∧ IsBoundary y) ∨
      ∃ e ∈ A, e.val = (x, y) ∨ e.val = (y, x))
  symm := by
    constructor
    intro x y h
    refine ⟨Ne.symm h.1, ?_⟩
    rcases h.2 with h | ⟨e, he, hxy⟩
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr ⟨e, he, hxy.symm⟩
  loopless := by
    constructor
    intro x h
    exact h.1 rfl

/-- Boundary cluster is counted once, including for the empty configuration. -/
def wiredClusterCount {d R : ℕ} (A : Config d R) : ℕ :=
  Nat.card (wiredGraph A).ConnectedComponent

def HitsBoundary {d R : ℕ} (A : Config d R) : Prop :=
  ∃ b : Vertex d R, IsBoundary b ∧ (wiredGraph A).Reachable (origin d R) b

def edgeCount (d R : ℕ) : ℕ := Fintype.card (Edge d R)

/-- Probability-coordinate FK weight, with no calibration constants. -/
def weight (d q R : ℕ) (A : Config d R) (p : ℝ) : ℝ :=
  (q : ℝ) ^ wiredClusterCount A * p ^ A.card *
    (1 - p) ^ (edgeCount d R - A.card)

def Z (d q R : ℕ) (p : ℝ) : ℝ := by
  classical
  exact ∑ A : Config d R, weight d q R A p

def C (d q R : ℕ) (p : ℝ) : ℝ := by
  classical
  exact ∑ A : Config d R, if HitsBoundary A then weight d q R A p else 0

def W (d q R : ℕ) (p : ℝ) : ℝ := C d q R p / Z d q R p

theorem weight_nonneg (d q R : ℕ) (A : Config d R) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ weight d q R A p := by
  have hp0 := hp.1
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  unfold weight
  positivity

theorem Z_nonneg (d q R : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ Z d q R p := by
  classical
  unfold Z
  exact Finset.sum_nonneg (fun A _ => weight_nonneg d q R A hp)

theorem C_nonneg (d q R : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ C d q R p := by
  classical
  unfold C
  apply Finset.sum_nonneg
  intro A _
  by_cases hA : HitsBoundary A
  · simpa [hA] using weight_nonneg d q R A hp
  · simp [hA]

theorem W_nonneg (d q R : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ W d q R p :=
  div_nonneg (C_nonneg d q R hp) (Z_nonneg d q R hp)

/-- Radius starts at 1: the origin is not a boundary vertex when d >= 1. -/
def theta_wired (d q : ℕ) (p : ℝ) : ℝ :=
  sInf (Set.range (fun n : ℕ => W d q (n + 1) p))

def percolatingParameters (d q : ℕ) : Set ℝ :=
  {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < theta_wired d q p}

/-- Physical critical threshold, as the wired finite-volume infimum. -/
def pc_inf (d q : ℕ) : ℝ := sInf (percolatingParameters d q)

theorem theta_le_W (d q : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    theta_wired d q p ≤ W d q (n + 1) p := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro y ⟨k, rfl⟩
    exact W_nonneg d q (k + 1) hp
  · exact ⟨n, rfl⟩

end
end PCD.IntegerFK
