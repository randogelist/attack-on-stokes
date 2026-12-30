import FrontierArchive.FiniteChecker.ReducedFrontier

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace CollatzReducedFrontier

open CollatzDaggerActual

/-- The nine exact affine rails in the already certified QM28 block. -/
inductive QM28Rail
  | r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7 | r8
  deriving DecidableEq, Repr

/-- Iteration depth of a rail from S(t)=32t+23. -/
def QM28Rail.depth : QM28Rail → Nat
  | .r0 => 0 | .r1 => 1 | .r2 => 2 | .r3 => 3 | .r4 => 4
  | .r5 => 5 | .r6 => 6 | .r7 => 7 | .r8 => 8

/-- Affine coefficient P in C^v(S(t)) = P*t+Q. -/
def QM28Rail.slope : QM28Rail → Nat
  | .r0 => 32 | .r1 => 96 | .r2 => 48 | .r3 => 144 | .r4 => 72
  | .r5 => 216 | .r6 => 108 | .r7 => 54 | .r8 => 27

/-- Affine constant Q in C^v(S(t)) = P*t+Q. -/
def QM28Rail.bias : QM28Rail → Nat
  | .r0 => 23 | .r1 => 70 | .r2 => 35 | .r3 => 106 | .r4 => 53
  | .r5 => 160 | .r6 => 80 | .r7 => 40 | .r8 => 20

def QM28Rail.value (r : QM28Rail) (t : Nat) : Nat :=
  r.slope * t + r.bias

/-- The nine rails, proved one step at a time from the same affine lemmas
    used in `block_holds`.  Keeping these proofs explicit avoids any generic
    simplifier path through Nat division/modulo. -/
theorem qm28_r0_exact (t : Nat) :
    iter 0 (S t) = 32 * t + 23 := by
  rfl

theorem qm28_r1_exact (t : Nat) :
    iter 1 (S t) = 96 * t + 70 := by
  change C (32 * t + 23) = 96 * t + 70
  exact C_odd_affine 16 11 t

theorem qm28_r2_exact (t : Nat) :
    iter 2 (S t) = 48 * t + 35 := by
  change C (C (32 * t + 23)) = 48 * t + 35
  rw [C_odd_affine 16 11 t]
  exact C_even_affine 48 35 t

theorem qm28_r3_exact (t : Nat) :
    iter 3 (S t) = 144 * t + 106 := by
  change C (C (C (32 * t + 23))) = 144 * t + 106
  rw [C_odd_affine 16 11 t, C_even_affine 48 35 t]
  exact C_odd_affine 24 17 t

theorem qm28_r4_exact (t : Nat) :
    iter 4 (S t) = 72 * t + 53 := by
  change C (C (C (C (32 * t + 23)))) = 72 * t + 53
  rw [C_odd_affine 16 11 t, C_even_affine 48 35 t,
      C_odd_affine 24 17 t]
  exact C_even_affine 72 53 t

theorem qm28_r5_exact (t : Nat) :
    iter 5 (S t) = 216 * t + 160 := by
  change C (C (C (C (C (32 * t + 23))))) = 216 * t + 160
  rw [C_odd_affine 16 11 t, C_even_affine 48 35 t,
      C_odd_affine 24 17 t, C_even_affine 72 53 t]
  exact C_odd_affine 36 26 t

theorem qm28_r6_exact (t : Nat) :
    iter 6 (S t) = 108 * t + 80 := by
  change C (C (C (C (C (C (32 * t + 23)))))) = 108 * t + 80
  rw [C_odd_affine 16 11 t, C_even_affine 48 35 t,
      C_odd_affine 24 17 t, C_even_affine 72 53 t,
      C_odd_affine 36 26 t]
  exact C_even_affine 108 80 t

theorem qm28_r7_exact (t : Nat) :
    iter 7 (S t) = 54 * t + 40 := by
  change C (C (C (C (C (C (C (32 * t + 23))))))) = 54 * t + 40
  rw [C_odd_affine 16 11 t, C_even_affine 48 35 t,
      C_odd_affine 24 17 t, C_even_affine 72 53 t,
      C_odd_affine 36 26 t, C_even_affine 108 80 t]
  exact C_even_affine 54 40 t

theorem qm28_r8_exact (t : Nat) :
    iter 8 (S t) = 27 * t + 20 := by
  exact block_holds t

/-- Exact nine-rail table, assembled only from the explicit clean rail lemmas. -/
theorem qm28_rail_exact (r : QM28Rail) (t : Nat) :
    iter r.depth (S t) = r.value t := by
  cases r with
  | r0 => exact qm28_r0_exact t
  | r1 => exact qm28_r1_exact t
  | r2 => exact qm28_r2_exact t
  | r3 => exact qm28_r3_exact t
  | r4 => exact qm28_r4_exact t
  | r5 => exact qm28_r5_exact t
  | r6 => exact qm28_r6_exact t
  | r7 => exact qm28_r7_exact t
  | r8 => exact qm28_r8_exact t

/-- Hitting any one of the nine affine rails is already a merge with S(t). -/
theorem hit_rail_implies_merge {m t u : Nat} (r : QM28Rail)
    (h : iter u m = r.value t) : Merge m (S t) := by
  refine ⟨u, r.depth, ?_⟩
  rw [qm28_rail_exact]
  exact h

/-- Hence a hit on any rail, together with the 28t size budget, is a complete
    QM28 witness at m. -/
theorem hit_rail_implies_QM28At {m t u : Nat} (r : QM28Rail)
    (h : iter u m = r.value t) (hsize : 28 * t ≤ m) : QM28At m := by
  exact ⟨t, hit_rail_implies_merge r h, hsize⟩

/-- A strict forward descent contradicts global least-bad minimality. -/
theorem global_bad_minimum_no_strict_iter_descent {m u : Nat}
    (hm : GlobalBadMinimum m) : ¬ iter u m < m := by
  intro hlt
  have hnative := global_bad_minimum_is_native hm
  have hpos : 0 < iter u m := by
    have hreachpos : ∀ j n, 0 < n → 0 < iter j n := by
      intro j
      induction j with
      | zero =>
          intro n hn
          exact hn
      | succ j ih =>
          intro n hn
          apply ih
          unfold C
          split <;> omega
    exact hreachpos u m hm.1
  have hmerge : Merge m (iter u m) := ⟨u, 0, rfl⟩
  have hle := hnative.2.2 (iter u m) hpos hmerge
  omega

/-- Search normal form for one reduced affine family. -/
def ReducedCell (r d s j : Nat) : Nat :=
  768 * (2^d * j + s) + r

/-- The source cell is an affine function of its free parameter. -/
theorem reducedCell_affine (r d s j : Nat) :
    ReducedCell r d s j = (768 * 2^d) * j + (768 * s + r) := by
  unfold ReducedCell
  ring

/-- A uniform strict affine descent closes an entire cell at once. -/
theorem affine_descent_closes_cell
    {r d s u A B : Nat}
    (hiter : ∀ j, iter u (ReducedCell r d s j) = A * j + B)
    (hA : A ≤ 768 * 2^d)
    (hB : B < 768 * s + r) :
    ∀ j, iter u (ReducedCell r d s j) < ReducedCell r d s j := by
  intro j
  rw [hiter j, reducedCell_affine]
  have hmul : A * j ≤ (768 * 2^d) * j := Nat.mul_le_mul_right j hA
  exact Nat.lt_of_le_of_lt
    (Nat.add_le_add_right hmul B)
    (Nat.add_lt_add_left hB ((768 * 2^d) * j))

/-- A uniform affine identification with any QM28 rail closes an entire cell
    into the QM28 witness relation. -/
theorem affine_rail_closes_cell
    {r d s u a b : Nat} (rail : QM28Rail)
    (hiter : ∀ j,
      iter u (ReducedCell r d s j) = rail.value (a * j + b))
    (hSlope : 28 * a ≤ 768 * 2^d)
    (hBias : 28 * b ≤ 768 * s + r) :
    ∀ j, QM28At (ReducedCell r d s j) := by
  intro j
  refine hit_rail_implies_QM28At rail (hiter j) ?_
  rw [reducedCell_affine]
  have hs := Nat.mul_le_mul_right j hSlope
  have hb := hBias
  calc
    28 * (a * j + b) = (28 * a) * j + 28 * b := by ring
    _ ≤ (768 * 2^d) * j + (768 * s + r) := Nat.add_le_add hs hb

/-- Mixed leaf semantics: either the whole affine cell has strict descent,
    or the whole affine cell has a QM28 rail witness. -/
def MixedCellClosed (r d s : Nat) : Prop :=
  (∃ u, ∀ j, iter u (ReducedCell r d s j) < ReducedCell r d s j) ∨
  (∀ j, QM28At (ReducedCell r d s j))

/-- For a hypothetical global minimum, a mixed closed cell can only close by
    its QM28 side: the descent side is impossible by minimality. -/
theorem global_minimum_mixed_cell_yields_QM28
    {m r d s j : Nat}
    (hm : GlobalBadMinimum m)
    (hmcell : m = ReducedCell r d s j)
    (hclosed : MixedCellClosed r d s) : QM28At m := by
  rcases hclosed with hdesc | hq
  · obtain ⟨u, hu⟩ := hdesc
    exfalso
    apply global_bad_minimum_no_strict_iter_descent hm
    rw [hmcell]
    exact hu j
  · rw [hmcell]
    exact hq j

end CollatzReducedFrontier

#check CollatzReducedFrontier.qm28_rail_exact
#check CollatzReducedFrontier.hit_rail_implies_QM28At
#check CollatzReducedFrontier.affine_descent_closes_cell
#check CollatzReducedFrontier.affine_rail_closes_cell
#check CollatzReducedFrontier.global_minimum_mixed_cell_yields_QM28

#print axioms CollatzReducedFrontier.qm28_r1_exact
#print axioms CollatzReducedFrontier.qm28_r4_exact
#print axioms CollatzReducedFrontier.qm28_r8_exact
#print axioms CollatzReducedFrontier.qm28_rail_exact
#print axioms CollatzReducedFrontier.affine_descent_closes_cell
#print axioms CollatzReducedFrontier.affine_rail_closes_cell
