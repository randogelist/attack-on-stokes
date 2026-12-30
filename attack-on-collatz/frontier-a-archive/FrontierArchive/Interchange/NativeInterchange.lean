import FrontierArchive.Interchange.NativeDaggerGeometry

set_option autoImplicit false

/-!
# Interchanging restart depth and the dyadic predecessor tower

This module uses the actual ordinary Collatz map and the actual square-root
restart constructed in `NativeDaggerGeometry`. Its sole final premise is
`InterchangePostulate`. The fixed-depth bound and terminal identification
are proved from the imported arithmetic partition and basin size bound.

The postulate is the exact quantified form of reverse liminf/sup interchange
for this Boolean array, whose fixed-depth limit is proved to be zero.
-/

namespace CollatzNativeInterchange

open CollatzNativeGeometry

def towerSource (c j : Nat) : Nat := 2 ^ j * c

def TowerEvent (c j k : Nat) : Prop := absorbed k (towerSource c j)

theorem C_DOUBLE (n : Nat) : C (2 * n) = n := by
  unfold C
  split <;> omega

theorem TOWER_STEP (c j : Nat) :
    C (towerSource c (j + 1)) = towerSource c j := by
  unfold towerSource
  have h : 2 ^ (j + 1) * c = 2 * (2 ^ j * c) := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
  rw [h, C_DOUBLE]

theorem TOWER_HIT (c j : Nat) :
    iterate C j (towerSource c j) = c := by
  induction j with
  | zero => simp [iterate, towerSource]
  | succ j ih =>
      change iterate C j (C (towerSource c (j + 1))) = c
      rw [TOWER_STEP]
      exact ih

theorem TOWER_POS {c : Nat} (hc : 0 < c) (j : Nat) :
    0 < towerSource c j :=
  Nat.mul_pos (Nat.pow_pos (by omega : 0 < (2 : Nat))) hc

theorem TOWER_PREDECESSOR {c : Nat} (hc : 0 < c) (j : Nat) :
    Predecessor c (towerSource c j) :=
  ⟨TOWER_POS hc j, j, TOWER_HIT c j⟩

theorem GOOD_BACKWARD_STEP {n : Nat} (h : Good (C n)) : Good n := by
  rcases h with ⟨k, hk⟩
  exact ⟨k + 1, hk⟩

theorem GOOD_FORWARD_STEP {n : Nat} (h : Good n) : Good (C n) := by
  rcases h with ⟨k, hk⟩
  cases k with
  | zero =>
      have hn : n = 1 := hk
      subst n
      exact ⟨2, rfl⟩
  | succ k => exact ⟨k, hk⟩

theorem GOOD_FORWARD_ITERATE (j n : Nat) (h : Good n) :
    Good (iterate C j n) := by
  induction j generalizing n with
  | zero => exact h
  | succ j ih => exact ih (C n) (GOOD_FORWARD_STEP h)

theorem GOOD_OF_ITERATE (j n : Nat)
    (h : Good (iterate C j n)) : Good n := by
  induction j generalizing n with
  | zero => exact h
  | succ j ih =>
      exact GOOD_BACKWARD_STEP (ih (C n) h)

theorem TOWER_GOOD_IFF (c j : Nat) :
    Good (towerSource c j) ↔ Good c := by
  constructor
  · intro h
    have hForward := GOOD_FORWARD_ITERATE j (towerSource c j) h
    rw [TOWER_HIT] at hForward
    exact hForward
  · intro h
    apply GOOD_OF_ITERATE j (towerSource c j)
    rw [TOWER_HIT]
    exact h

theorem TOWER_BAD_IFF {c : Nat} (hc : 0 < c) (j : Nat) :
    Bad (towerSource c j) ↔ Bad c := by
  constructor
  · intro h
    exact ⟨hc, fun hg => h.2 ((TOWER_GOOD_IFF c j).2 hg)⟩
  · intro h
    exact ⟨TOWER_POS hc j, fun hg => h.2 ((TOWER_GOOD_IFF c j).1 hg)⟩

theorem TERMINAL_IFF_BAD {c : Nat} (hc : 0 < c) (j : Nat) :
    (∃ k : Nat, TowerEvent c j k) ↔ Bad c := by
  exact (ABSORBED_IFF_BAD (towerSource c j)).trans (TOWER_BAD_IFF hc j)

theorem NO_TERMINAL_IFF_GOOD {c : Nat} (hc : 0 < c) (j : Nat) :
    (∀ k : Nat, ¬ TowerEvent c j k) ↔ Good c := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hNotGood
    rcases (TERMINAL_IFF_BAD hc j).2 ⟨hc, hNotGood⟩ with ⟨k, hk⟩
    exact h k hk
  · intro hGood k hk
    exact ((TERMINAL_IFF_BAD hc j).1 ⟨k, hk⟩).2 hGood

theorem INDEX_LE_TWO_POW (j : Nat) : j ≤ 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hp : 0 < (2 : Nat) ^ j := Nat.pow_pos (by omega)
      rw [Nat.pow_succ]
      omega

/-- Explicit finite-depth cutoff, uniform over all larger tower indices. -/
theorem FIXED_DEPTH_CUTOFF {c : Nat} (hc : 0 < c) (k j : Nat)
    (hj : (2 * c) ^ (2 ^ k) ≤ j) : ¬ TowerEvent c j k := by
  intro hEvent
  have hSupport := BASIN_EARLY_SIZE_BOUND (TOWER_PREDECESSOR hc j) hEvent
  have hcOne : 1 ≤ c := by omega
  have hScale : 2 ^ j ≤ towerSource c j := by
    unfold towerSource
    have hMul := Nat.mul_le_mul_left (2 ^ j) hcOne
    simpa only [Nat.mul_one] using hMul
  have hLower : (2 * c) ^ (2 ^ k) ≤ towerSource c j :=
    Nat.le_trans hj (Nat.le_trans (INDEX_LE_TWO_POW j) hScale)
  omega

theorem FIXED_DEPTH_EVENTUALLY_ZERO {c : Nat} (hc : 0 < c) (k : Nat) :
    ∃ J : Nat, ∀ j : Nat, J ≤ j → ¬ TowerEvent c j k := by
  exact ⟨(2 * c) ^ (2 ^ k), fun j hj => FIXED_DEPTH_CUTOFF hc k j hj⟩

def FixedDepthCofinalZero (c : Nat) : Prop :=
  ∀ k J : Nat, ∃ j : Nat, J ≤ j ∧ ¬ TowerEvent c j k

def CommonCofinalZero (c : Nat) : Prop :=
  ∀ J : Nat, ∃ j : Nat, J ≤ j ∧ ∀ k : Nat, ¬ TowerEvent c j k

/-- The only postulate: commute the cofinal tower quantifier past all depths. -/
def InterchangePostulate : Prop :=
  ∀ c : Nat, 0 < c → FixedDepthCofinalZero c → CommonCofinalZero c

theorem FIXED_DEPTH_COFINALLY_ZERO {c : Nat} (hc : 0 < c) :
    FixedDepthCofinalZero c := by
  intro k J
  rcases FIXED_DEPTH_EVENTUALLY_ZERO hc k with ⟨J₀, hJ₀⟩
  exact ⟨max J J₀, Nat.le_max_left _ _, hJ₀ _ (Nat.le_max_right _ _)⟩

theorem COMMON_COFINAL_ZERO_IFF_GOOD {c : Nat} (hc : 0 < c) :
    CommonCofinalZero c ↔ Good c := by
  constructor
  · intro h
    rcases h 0 with ⟨j, _hj, hNone⟩
    exact (NO_TERMINAL_IFF_GOOD hc j).1 hNone
  · intro hGood J
    exact ⟨J, Nat.le_refl _, (NO_TERMINAL_IFF_GOOD hc J).2 hGood⟩

theorem INTERCHANGE_POSTULATE_IMPLIES_COLLATZ
    (hInterchange : InterchangePostulate) : Collatz := by
  intro c hc
  change Good c
  exact (COMMON_COFINAL_ZERO_IFF_GOOD hc).1
    (hInterchange c hc (FIXED_DEPTH_COFINALLY_ZERO hc))

theorem COLLATZ_IMPLIES_INTERCHANGE_POSTULATE
    (hCollatz : Collatz) : InterchangePostulate := by
  intro c hc _hFixed
  exact (COMMON_COFINAL_ZERO_IFF_GOOD hc).2 (hCollatz c hc)

theorem INTERCHANGE_POSTULATE_IFF_COLLATZ :
    InterchangePostulate ↔ Collatz :=
  ⟨INTERCHANGE_POSTULATE_IMPLIES_COLLATZ,
    COLLATZ_IMPLIES_INTERCHANGE_POSTULATE⟩

end CollatzNativeInterchange
