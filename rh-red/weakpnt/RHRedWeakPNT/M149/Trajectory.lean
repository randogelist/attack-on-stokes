import RHRed.GIGAGP.M149Proof.Initial
import RHRed.GIGAGP.M149Proof.Tape
import RHRedWeakPNT.M149.Main

/-!
# From physical comparison checkpoints to the Dirichlet GRH criterion

The initial comparison follows by direct table reduction. Progress concerns
the finite path between successive comparison configurations after a pass.
The comparison itself is handled by the binary-table theorem flag_iff.
Only the forward direction requires analytic and finite inputs.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace GPArithmetic.M149.Trajectory

open Machine

/-- At the comparison instruction the tape suffix has runs for n, the
physical modulus q, and the cleared candidate. Both ends allow padding. -/
def checkpoint (q n : ℕ) (c : Config) : Prop :=
  ∃ p z : ℕ, c = flag (A q n) (B q n) p
    (bits true (n + 1) (false :: bits true q (false :: true :: bits false z [])))

def visit (q n t : ℕ) : Prop := checkpoint q n (run t blank)

/-- The first comparison follows directly from the blank tape. -/
theorem first_visit : visit 2 0 1021 := by
  refine ⟨2, 7, ?_⟩
  have hu : U 2 0 = 1 := by
    simp [U, Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1)]
  have ha : A 2 0 = 1 := by simp [A, hu]
  have hb : B 2 0 = 1 := by simp [B, hu]
  rewrite [ha, hb]
  exact first_flag

/-- Only the move to a strictly later checkpoint after a pass remains. -/
structure Progress : Prop where
  advance : ∀ q n t, Admissible q n → visit q n t → A q n ≤ B q n →
    ∃ u, t < u ∧ visit (if n = 0 then 2 else q + 1) (if n = 0 then q else n - 1) u

/-- A failing checkpoint forces an actual blank-tape halt. -/
theorem halt_of_failure {q n t : ℕ} (h : visit q n t) (bad : B q n < A q n) :
    HaltsOnBlank := by
  obtain ⟨p, z, he⟩ := h
  apply (halts_run t blank).mpr
  rw [he, flag_iff]
  exact Or.inl bad

private theorem next_ok {q n : ℕ} (h : Admissible q n) :
    Admissible (if n = 0 then 2 else q + 1) (if n = 0 then q else n - 1) := by
  unfold Admissible at *
  split <;> omega

/-- Only the computation of the two products on reachable inputs after
the first pair remains. No scheduling or halting condition is assumed. -/
def Evaluates : Prop :=
  ∀ q n p z : ℕ, Admissible q n → 2 < q + n → (∃ i, run i blank = prep q n p z) →
    ∃ j p' z', run j (prep q n p z) = flag (A q n) (B q n) p' (pairRight q n z')

private theorem next_prep (q n p z : ℕ) :
    ∃ j z', run j (nextPair q n p z) =
      prep (if n = 0 then 2 else q + 1) (if n = 0 then q else n - 1) p z' := by
  cases n with
  | zero => exact ⟨_, _, zero_advance q p z⟩
  | succ n => exact ⟨_, _, positive_advance q n p z⟩

/-- The comparison, reset and diagonal successor have positive total
duration. A product computation of any finite length therefore suffices. -/
theorem progress_of_evaluates (e : Evaluates) : Progress := by
  constructor
  intro q n t hqn hv hle
  obtain ⟨p, z, he⟩ := hv
  obtain ⟨k, hk⟩ := flag_progress _ _ p (pairRight q n z) hle
  let p' := p + (1 + 4 + A q n + (B q n + 1)) - 11
  obtain ⟨j, z', hj⟩ := next_prep q n p' z
  let a := if n = 0 then 2 else q + 1
  let b := if n = 0 then q else n - 1
  have reached : run (t + (k + 1) + j) blank = prep a b p' z' := by
    change run t blank = flag (A q n) (B q n) p (pairRight q n z) at he
    rw [Machine.run_add _ j, Machine.run_add t, he, hk]
    exact hj
  have hab : 2 < a + b := by
    unfold a b
    unfold Admissible at hqn
    split <;> omega
  obtain ⟨u, p'', z'', hu⟩ := e a b p' z' (next_ok hqn) hab ⟨_, reached⟩
  refine ⟨t + (k + 1) + j + u, by omega, p'', z'', ?_⟩
  rw [Machine.run_add _ u, reached]
  exact hu

/-- Under nonhalting every comparison reached must pass. Iterating the
actual successor rule covers a whole diagonal and then the next one. -/
theorem comparisons_of_nonhalt (s : Progress) (inf : ¬ HaltsOnBlank) :
    Comparisons := by
  have move : ∀ q n, Admissible q n → (∃ t, visit q n t) →
      ∃ u, visit (if n = 0 then 2 else q + 1) (if n = 0 then q else n - 1) u := by
    rintro q n h ⟨t, ht⟩
    obtain ⟨u, _, hu⟩ := s.advance q n t h ht
      (le_of_not_gt fun bad => inf (halt_of_failure ht bad))
    exact ⟨u, hu⟩
  have along : ∀ a b : ℕ, (a + b) % 2 = 0 → (∃ t, visit 2 (a + b) t) →
      ∃ u, visit (2 + a) b u := by
    intro a
    induction a with
    | zero =>
      intro b _ h
      simpa using h
    | succ a ih =>
      intro b h h0
      have ei : a + 1 + b = a + (b + 1) := by omega
      rw [ei] at h0
      have v := ih (b + 1) (by omega) h0
      have hv := move (2 + a) (b + 1) (by unfold Admissible; omega) v
      simpa only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Nat.add_assoc] using hv
  have row : ∀ k : ℕ, ∃ t, visit 2 (2 * k) t := by
    intro k
    induction k with
    | zero => exact ⟨1021, first_visit⟩
    | succ k ih =>
      have v := along (2 * k) 0 (by omega) ih
      have hv := move (2 + 2 * k) 0 (by unfold Admissible; omega) v
      rw [show 2 * (k + 1) = 2 + 2 * k by omega]
      simpa using hv
  intro q n h
  unfold Admissible at h
  let a := q - 2
  have ha : 2 + a = q := by dsimp [a]; omega
  have v := row ((a + n) / 2)
  rw [show 2 * ((a + n) / 2) = a + n by omega] at v
  obtain ⟨t, ht⟩ := along a n (by omega) v
  rw [ha] at ht
  exact le_of_not_gt fun bad => inf (halt_of_failure ht bad)

/-- Passing forever supplies checkpoints at unbounded physical times.
An absorbing terminal configuration cannot occur before such a checkpoint. -/
theorem nonhalt_of_comparisons (s : Progress) (h : Comparisons) : ¬ HaltsOnBlank := by
  have far : ∀ k : ℕ, ∃ q n t, Admissible q n ∧ k ≤ t ∧ visit q n t := by
    intro k
    induction k with
    | zero =>
      exact ⟨2, 0, 1021, by unfold Admissible; decide, Nat.zero_le _, first_visit⟩
    | succ k ih =>
      obtain ⟨q, n, t, hqn, hkt, v⟩ := ih
      obtain ⟨u, htu, hu⟩ := s.advance q n t hqn v (h q n hqn)
      exact ⟨_, _, u, next_ok hqn, by omega, hu⟩
  rintro ⟨m, hm⟩
  obtain ⟨q, n, t, _, hmt, v⟩ := far m
  obtain ⟨p, z, he⟩ := v
  have ht : run t blank = run m blank := by
    calc
      run t blank = run (m + (t - m)) blank := by rw [Nat.add_sub_of_le hmt]
      _ = run m blank := by rw [Machine.run_add, run_terminal _ hm]
  rw [← ht, he] at hm
  change some (135 : State) = none at hm
  cases hm

theorem nonhalt_iff_comparisons (s : Progress) :
    (¬ HaltsOnBlank) ↔ Comparisons :=
  ⟨comparisons_of_nonhalt s, nonhalt_of_comparisons s⟩

theorem nonhalt_iff_allGIGA (s : Progress) :
    (¬ HaltsOnBlank) ↔ AllGIGA :=
  (nonhalt_iff_comparisons s).trans comparisons_iff_allGIGA

/-- The reverse direction needs only the physical product computation. -/
theorem dirichlet_of_nonhalt (e : Evaluates) (h : ¬ HaltsOnBlank) :
    DirichletLZerosOnLine :=
  dirichlet_of_allGIGA ((Trajectory.nonhalt_iff_allGIGA (progress_of_evaluates e)).mp h)

/-- The forward direction adds an explicit-formula bound on the grid
and the bounded comparisons. Both are explicit premises of this result. -/
theorem nonhalt_iff_dirichlet (e : Evaluates)
    (hg : DirichletLZerosOnLine → GridFormula) (hf : FiniteComparisons) :
    (¬ HaltsOnBlank) ↔ DirichletLZerosOnLine :=
  (Trajectory.nonhalt_iff_allGIGA (progress_of_evaluates e)).trans
    (dirichlet_iff_allGIGA hg hf).symm

/-- The five-pass routine computes the two products on every admissible
input, including the reachable inputs used in the checkpoint argument. -/
theorem evaluates : Evaluates := by
  intro q n p z h _ _
  exact (Machine.implements q h.1).pass_run n p z h

/-- The literal binary table halts exactly on existence of a strict reversal. -/
theorem halt_iff_violation :
    HaltsOnBlank ↔ ∃ q n, Admissible q n ∧ B q n < A q n := by
  have he := nonhalt_iff_comparisons (progress_of_evaluates evaluates)
  constructor
  · intro h
    by_contra hn
    refine he.mpr ?_ h
    intro q n hqn
    exact le_of_not_gt fun bad => hn ⟨q, n, hqn, bad⟩
  · rintro ⟨q, n, hqn, bad⟩
    exact Classical.byContradiction fun h => (Nat.not_lt_of_ge (he.mp h q n hqn)) bad

/-- No machine or analytic hypothesis beyond blank nonhalting. -/
theorem grh_of_nonhalt (h : ¬ HaltsOnBlank) : DirichletLZerosOnLine :=
  dirichlet_of_nonhalt evaluates h

theorem halt_of_not_grh (h : ¬ DirichletLZerosOnLine) : HaltsOnBlank :=
  Classical.byContradiction fun hn => h (grh_of_nonhalt hn)

/-- Only the forward analytic and finite premises remain. -/
theorem nonhalt_iff_grh
    (hg : DirichletLZerosOnLine → GridFormula) (hf : FiniteComparisons) :
    (¬ HaltsOnBlank) ↔ DirichletLZerosOnLine :=
  nonhalt_iff_dirichlet evaluates hg hf

#print axioms Machine.unique_halt
#print axioms Machine.haltsOnBlank_iff_firstPair
#print axioms Machine.flag_iff
#print axioms first_visit
#print axioms Machine.second_pair
#print axioms halt_of_failure
#print axioms Trajectory.nonhalt_iff_allGIGA
#print axioms progress_of_evaluates
#print axioms dirichlet_of_nonhalt
#print axioms nonhalt_iff_dirichlet
#print axioms evaluates
#print axioms halt_iff_violation
#print axioms grh_of_nonhalt
#print axioms halt_of_not_grh
#print axioms nonhalt_iff_grh

end GPArithmetic.M149.Trajectory
