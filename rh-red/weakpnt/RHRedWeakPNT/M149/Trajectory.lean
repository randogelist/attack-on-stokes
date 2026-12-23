import RHRed.GIGAGP.M149Proof.Initial
import RHRed.GIGAGP.M149Proof.Forward
import RHRed.GIGAGP.M149Proof.Reverse

/-!
# From physical comparison checkpoints to the Dirichlet GRH criterion

The initial comparison follows by direct table reduction. Progress concerns
the finite path between successive comparison configurations after a pass.
The comparison itself is handled by the binary-table theorem flag_iff.
The analytic hypotheses of the two directions are separate.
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
  rw [ha, hb]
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

private theorem run_add (m n : ℕ) (c : Config) :
    run (m + n) c = run n (run m c) := by
  induction m generalizing c with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (step c)

private theorem stopped {c : Config} (h : c.state = none) (n : ℕ) :
    run n c = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change run n (step c) = c
    rw [show step c = c by simp [step, h], ih]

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
      _ = run m blank := by rw [run_add, stopped hm]
  rw [← ht, he] at hm
  change some (135 : State) = none at hm
  cases hm

theorem nonhalt_iff_comparisons (s : Progress) :
    (¬ HaltsOnBlank) ↔ Comparisons :=
  ⟨comparisons_of_nonhalt s, nonhalt_of_comparisons s⟩

theorem nonhalt_iff_allGIGA (s : Progress) :
    (¬ HaltsOnBlank) ↔ AllGIGA :=
  (nonhalt_iff_comparisons s).trans comparisons_iff_allGIGA

/-- Monotonicity handles the small indices independently of the explicit
formula and the finite numerical checks. -/
theorem easy_range (q n : ℕ) (h : n ≤ q) : A q n ≤ B q n := by
  have ht : 2 * n ^ 2 ≤ n * (n + q) := by
    calc
      2 * n ^ 2 = n * (n + n) := by ring
      _ ≤ n * (n + q) := Nat.mul_le_mul_left n (Nat.add_le_add_left h n)
  have hl := log_U_mono q ht
  have h0 := pos_U q (2 * n ^ 2)
  have h1 := pos_U q (n * (n + q))
  have hu : U q (2 * n ^ 2) ≤ U q (n * (n + q)) := by
    have hr := (Real.log_le_log_iff (by exact_mod_cast h0 : (0 : ℝ) < U q (2 * n ^ 2))
      (by exact_mod_cast h1 : (0 : ℝ) < U q (n * (n + q)))).mp hl
    exact_mod_cast hr
  exact hu.trans (by
    change U q (n * (n + q)) ≤ U q (n * (n + q)) ^ 4
    simpa only [pow_one] using
      (pow_le_pow_right₀ (show 1 ≤ U q (n * (n + q)) from h1) (by decide : 1 ≤ 4)))

theorem all_comparisons (f : ForwardEstimates) : Comparisons := by
  intro q n h
  rcases le_or_gt n q with hn | hn
  · exact easy_range q n hn
  · exact comparison_of_forwardEstimates f h.1 hn

/-- The nonhalting criterion for the concrete table, conditional on the
physical trajectory, qualitative lower estimate and forward estimates. -/
theorem nonhalt_iff_dirichlet (s : Progress) (pnt : QualitativeLower)
    (f : CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis → ForwardEstimates) :
    (¬ HaltsOnBlank) ↔ CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis := by
  exact (nonhalt_iff_comparisons s).trans
    ⟨fun h => dirichlet_of_comparisons h pnt, fun g => all_comparisons (f g)⟩

#print axioms Machine.unique_halt
#print axioms Machine.haltsOnBlank_iff_firstPair
#print axioms Machine.flag_iff
#print axioms first_visit
#print axioms Machine.second_pair
#print axioms halt_of_failure
#print axioms nonhalt_iff_allGIGA
#print axioms easy_range
#print axioms nonhalt_iff_dirichlet

end GPArithmetic.M149.Trajectory
