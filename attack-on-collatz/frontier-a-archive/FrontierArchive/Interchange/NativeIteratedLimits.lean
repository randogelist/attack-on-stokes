import FrontierArchive.Interchange.NativeInterchange

set_option autoImplicit false

/-!
# Literal iterated limits of the actual restart array

All inner limits here stabilize exactly, so they are encoded by eventual
equality. This is an exact discrete limit, and also implies the corresponding
ordinary real limit after embedding the values zero and one into the reals.

For `U c j k`, the first coordinate j indexes ordinary dyadic predecessors,
and k is the number of actual square-root restarts. `IteratedLimit A v`
takes the limit in the second coordinate first, then the first coordinate.
-/

namespace CollatzNativeLimits

open CollatzNativeGeometry CollatzNativeInterchange

def EventuallyEq (f : Nat → Nat) (v : Nat) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n → f n = v

theorem EVENTUALLY_EQ_CONST (v : Nat) :
    EventuallyEq (fun _ : Nat => v) v :=
  ⟨0, fun _ _ => rfl⟩

theorem EVENTUALLY_EQ_UNIQUE {f : Nat → Nat} {u v : Nat}
    (hu : EventuallyEq f u) (hv : EventuallyEq f v) : u = v := by
  rcases hu with ⟨N, hN⟩
  rcases hv with ⟨M, hM⟩
  exact (hN (max N M) (Nat.le_max_left _ _)).symm.trans
    (hM (max N M) (Nat.le_max_right _ _))

/-- Inner second-coordinate limits, followed by the first-coordinate limit. -/
def IteratedLimit (A : Nat → Nat → Nat) (v : Nat) : Prop :=
  ∃ inner : Nat → Nat,
    (∀ i : Nat, EventuallyEq (fun j : Nat => A i j) (inner i)) ∧
    EventuallyEq inner v

def transpose (A : Nat → Nat → Nat) (i j : Nat) : Nat := A j i

theorem ITERATED_LIMIT_UNIQUE {A : Nat → Nat → Nat} {u v : Nat}
    (hu : IteratedLimit A u) (hv : IteratedLimit A v) : u = v := by
  rcases hu with ⟨innerU, hInnerU, hOuterU⟩
  rcases hv with ⟨innerV, hInnerV, hOuterV⟩
  have hSame : innerU = innerV :=
    funext (fun i => EVENTUALLY_EQ_UNIQUE (hInnerU i) (hInnerV i))
  rw [← hSame] at hOuterV
  exact EVENTUALLY_EQ_UNIQUE hOuterU hOuterV

noncomputable def U (c j k : Nat) : Nat := by
  classical
  exact if TowerEvent c j k then 1 else 0

noncomputable def badBit (c : Nat) : Nat := by
  classical
  exact if Bad c then 1 else 0

theorem U_ZERO_OR_ONE (c j k : Nat) : U c j k = 0 ∨ U c j k = 1 := by
  classical
  by_cases h : TowerEvent c j k
  · exact Or.inr (by simp [U, h])
  · exact Or.inl (by simp [U, h])

theorem ABSORBED_MONOTONE {n k l : Nat} (hkl : k ≤ l)
    (hA : absorbed k n) : absorbed l n := by
  refine ⟨hA.1, ?_⟩
  have hSplit : jiter l n = jiter (l - k) (jiter k n) := by
    change iterate J l n = iterate J (l - k) (iterate J k n)
    have h := iterate_add J k (l - k) n
    rw [Nat.add_sub_of_le hkl] at h
    exact h
  rw [hSplit, hA.2, jiter_zero_start]

theorem TOWER_EVENT_MONOTONE {c j k l : Nat} (hkl : k ≤ l)
    (h : TowerEvent c j k) : TowerEvent c j l :=
  ABSORBED_MONOTONE hkl h

theorem BAD_BIT_ZERO_IFF_GOOD {c : Nat} (hc : 0 < c) :
    badBit c = 0 ↔ Good c := by
  constructor
  · intro hZero
    apply Classical.byContradiction
    intro hNotGood
    have hBad : Bad c := ⟨hc, hNotGood⟩
    have hOne : badBit c = 1 := by simp [badBit, hBad]
    omega
  · intro hGood
    have hNotBad : ¬ Bad c := fun h => h.2 hGood
    simp [badBit, hNotBad]

/-- For fixed restart depth, the predecessor-tower limit is zero. -/
theorem FIXED_DEPTH_LIMIT_ZERO {c : Nat} (hc : 0 < c) (k : Nat) :
    EventuallyEq (fun j : Nat => U c j k) 0 := by
  rcases FIXED_DEPTH_EVENTUALLY_ZERO hc k with ⟨J, hJ⟩
  refine ⟨J, ?_⟩
  intro j hj
  have hNo := hJ j hj
  simp [U, hNo]

/-- For fixed predecessor, the restart-depth limit is exactly its bad bit. -/
theorem FIXED_TOWER_LIMIT_BAD_BIT {c : Nat} (hc : 0 < c) (j : Nat) :
    EventuallyEq (fun k : Nat => U c j k) (badBit c) := by
  classical
  by_cases hBad : Bad c
  · rcases (TERMINAL_IFF_BAD hc j).2 hBad with ⟨K, hK⟩
    refine ⟨K, ?_⟩
    intro k hk
    have hEvent := TOWER_EVENT_MONOTONE hk hK
    simp [U, badBit, hBad, hEvent]
  · refine ⟨0, ?_⟩
    intro k _hk
    have hNo : ¬ TowerEvent c j k :=
      fun h => hBad ((TERMINAL_IFF_BAD hc j).1 ⟨k, h⟩)
    simp [U, badBit, hBad, hNo]

/-- lim_j lim_k U(c,j,k) equals the indicator that c is bad. -/
theorem DEPTH_THEN_TOWER_LIMIT {c : Nat} (hc : 0 < c) :
    IteratedLimit (U c) (badBit c) :=
  ⟨fun _ : Nat => badBit c, FIXED_TOWER_LIMIT_BAD_BIT hc,
    EVENTUALLY_EQ_CONST (badBit c)⟩

/-- lim_k lim_j U(c,j,k) is always zero. -/
theorem TOWER_THEN_DEPTH_LIMIT {c : Nat} (hc : 0 < c) :
    IteratedLimit (transpose (U c)) 0 :=
  ⟨fun _ : Nat => 0, FIXED_DEPTH_LIMIT_ZERO hc, EVENTUALLY_EQ_CONST 0⟩

/-- The only premise: both orders of the actual iterated limit have one value. -/
def InterchangePostulate : Prop :=
  ∀ c : Nat, 0 < c → ∃ v : Nat,
    IteratedLimit (U c) v ∧ IteratedLimit (transpose (U c)) v

theorem INTERCHANGE_POSTULATE_IMPLIES_COLLATZ
    (hInterchange : InterchangePostulate) : Collatz := by
  intro c hc
  rcases hInterchange c hc with ⟨v, hDepthTower, hTowerDepth⟩
  have hBad : v = badBit c :=
    ITERATED_LIMIT_UNIQUE hDepthTower (DEPTH_THEN_TOWER_LIMIT hc)
  have hZero : v = 0 :=
    ITERATED_LIMIT_UNIQUE hTowerDepth (TOWER_THEN_DEPTH_LIMIT hc)
  exact (BAD_BIT_ZERO_IFF_GOOD hc).1 (hBad.symm.trans hZero)

theorem COLLATZ_IMPLIES_INTERCHANGE_POSTULATE
    (hCollatz : Collatz) : InterchangePostulate := by
  intro c hc
  have hZero : badBit c = 0 := (BAD_BIT_ZERO_IFF_GOOD hc).2 (hCollatz c hc)
  refine ⟨0, ?_, TOWER_THEN_DEPTH_LIMIT hc⟩
  rw [← hZero]
  exact DEPTH_THEN_TOWER_LIMIT hc

theorem INTERCHANGE_POSTULATE_IFF_COLLATZ :
    InterchangePostulate ↔ Collatz :=
  ⟨INTERCHANGE_POSTULATE_IMPLIES_COLLATZ,
    COLLATZ_IMPLIES_INTERCHANGE_POSTULATE⟩

theorem ITERATED_POSTULATE_IFF_COFINAL_POSTULATE :
    InterchangePostulate ↔ CollatzNativeInterchange.InterchangePostulate := by
  constructor
  · intro h
    exact CollatzNativeInterchange.COLLATZ_IMPLIES_INTERCHANGE_POSTULATE
      (INTERCHANGE_POSTULATE_IMPLIES_COLLATZ h)
  · intro h
    exact COLLATZ_IMPLIES_INTERCHANGE_POSTULATE
      (CollatzNativeInterchange.INTERCHANGE_POSTULATE_IMPLIES_COLLATZ h)

end CollatzNativeLimits
