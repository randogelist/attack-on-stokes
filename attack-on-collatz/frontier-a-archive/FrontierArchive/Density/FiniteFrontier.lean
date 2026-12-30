import FrontierArchive.Density.CollatzDensity

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FiniteFrontier

open CollatzAP CollatzDensity DensityCounts

/-- A computable finite-time termination certificate, including time zero. -/
def reachesWithin : Nat → Nat → Bool
  | 0, n => n == 1
  | h + 1, n => (n == 1) || reachesWithin h (H n)

theorem reachesWithin_iff (h n : Nat) :
    reachesWithin h n = true ↔ ∃ j, j ≤ h ∧ orbit j n = 1 := by
  induction h generalizing n with
  | zero => simp [reachesWithin, orbit]
  | succ h ih =>
    simp only [reachesWithin, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (hn | hr)
      · exact ⟨0, by omega, hn⟩
      · obtain ⟨j, hj, ht⟩ := (ih (H n)).mp hr
        exact ⟨j + 1, by omega, by rw [orbit_succ_first]; exact ht⟩
    · rintro ⟨j, hj, ht⟩
      cases j with
      | zero => exact Or.inl ht
      | succ j =>
        right
        apply (ih (H n)).mpr
        exact ⟨j, by omega, by simpa only [orbit_succ_first] using ht⟩

theorem reachesWithin_mono {h k n : Nat} (hhk : h ≤ k)
    (hn : reachesWithin h n = true) : reachesWithin k n = true := by
  obtain ⟨j, hj, ht⟩ := (reachesWithin_iff h n).mp hn
  exact (reachesWithin_iff k n).mpr ⟨j, by omega, ht⟩

theorem reachesWithin_terminates {h n : Nat} (hn : reachesWithin h n = true) :
    Terminates n := by
  obtain ⟨j, _, hj⟩ := (reachesWithin_iff h n).mp hn
  exact ⟨j, hj⟩

theorem terminates_iff_finite_certificate (n : Nat) :
    Terminates n ↔ ∃ h, reachesWithin h n = true := by
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h, (reachesWithin_iff h n).mpr ⟨h, Nat.le_refl h, hh⟩⟩
  · rintro ⟨h, hh⟩
    exact reachesWithin_terminates hh

/-- Distinct progression parameters not certified by time h. This definition computes. -/
def unresolved (h X : Nat) : Nat :=
  (List.range X).countP (fun t => !(reachesWithin h (P t)))

theorem unresolved_eq_count (h X : Nat) :
    unresolved h X = count (fun t => reachesWithin h (P t) ≠ true) X := by
  classical
  unfold unresolved count members
  rw [← List.countP_eq_length_filter]
  apply List.countP_congr
  intro t _
  simp

theorem bad_count_le_unresolved (h X : Nat) :
    count (fun t => ¬ Terminates (P t)) X ≤ unresolved h X := by
  rw [unresolved_eq_count]
  exact count_mono (Nat.le_refl X) (by
    intro t _ ht hh
    exact ht (reachesWithin_terminates hh))

theorem unresolved_antitone_time {h k : Nat} (hhk : h ≤ k) (X : Nat) :
    unresolved k X ≤ unresolved h X := by
  rw [unresolved_eq_count, unresolved_eq_count]
  exact count_mono (Nat.le_refl X) (by
    intro t _ ht hh
    exact ht (reachesWithin_mono hhk hh))

/-- At each fixed finite cutoff, all terminating inputs have a common finite budget. -/
theorem finite_cutoff_budget (X : Nat) : ∃ h, ∀ t, t < X →
    (Terminates (P t) ↔ reachesWithin h (P t) = true) := by
  classical
  induction X with
  | zero => exact ⟨0, by intro t ht; omega⟩
  | succ X ih =>
    obtain ⟨h, hh⟩ := ih
    by_cases ht : Terminates (P X)
    · obtain ⟨k, hk⟩ := (terminates_iff_finite_certificate (P X)).mp ht
      refine ⟨h + k, ?_⟩
      intro t htX
      constructor
      · intro hterm
        by_cases he : t = X
        · subst t
          exact reachesWithin_mono (by omega) hk
        · exact reachesWithin_mono (by omega) ((hh t (by omega)).mp hterm)
      · exact reachesWithin_terminates
    · refine ⟨h, ?_⟩
      intro t htX
      by_cases he : t = X
      · subst t
        exact ⟨fun hterm => (ht hterm).elim,
          fun hh => reachesWithin_terminates hh⟩
      · exact hh t (by omega)

theorem unresolved_exact_at_finite_cutoff (X : Nat) :
    ∃ h, unresolved h X = count (fun t => ¬ Terminates (P t)) X := by
  obtain ⟨h, hh⟩ := finite_cutoff_budget X
  refine ⟨h, ?_⟩
  rw [unresolved_eq_count]
  apply Nat.le_antisymm
  · exact count_mono (Nat.le_refl X) (by
      intro t ht hn hterm
      exact hn ((hh t ht).mp hterm))
  · exact count_mono (Nat.le_refl X) (by
      intro t ht hn hhit
      exact hn ((hh t ht).mpr hhit))

/-- A single exact finite inequality. No nontermination predicate occurs here. -/
def Certificate (q X h : Nat) : Prop :=
  0 < q ∧ q ≤ X ∧ q * unresolved h X < X

instance (q X h : Nat) : Decidable (Certificate q X h) := by
  unfold Certificate
  infer_instance

/-- The new open target: exact certificates of arbitrarily high reciprocal accuracy. -/
def ArbitrarilyAccurateCertificates : Prop :=
  ∀ q, 0 < q → ∃ X h, Certificate q X h

theorem certificates_imply_density_one
    (hc : ArbitrarilyAccurateCertificates) : ProgressionDensityOne := by
  intro c hcpos X₀
  let q := c + X₀
  have hq : 0 < q := by dsimp [q]; omega
  obtain ⟨X, h, _, hqX, hh⟩ := hc q hq
  refine ⟨X, by dsimp [q] at hqX; omega, by omega, ?_⟩
  have hb := Nat.mul_le_mul_left c (bad_count_le_unresolved h X)
  have hmul := Nat.mul_le_mul_right (unresolved h X) (show c ≤ q by dsimp [q]; omega)
  change c * count (fun t => ¬ Terminates (P t)) X < X
  omega

theorem density_one_implies_certificates
    (hd : ProgressionDensityOne) : ArbitrarilyAccurateCertificates := by
  intro q hq
  obtain ⟨X, hX, _, hs⟩ := hd q hq q
  obtain ⟨h, hh⟩ := unresolved_exact_at_finite_cutoff X
  exact ⟨X, h, hq, hX, by rw [hh]; exact hs⟩

theorem certificates_iff_density_one :
    ArbitrarilyAccurateCertificates ↔ ProgressionDensityOne :=
  ⟨certificates_imply_density_one, density_one_implies_certificates⟩

theorem conditional_ordinary_collatz_from_certificates
    (external : PredecessorDensity) (project : ArbitrarilyAccurateCertificates) :
    OrdinaryCollatz :=
  conditional_ordinary_collatz external (certificates_imply_density_one project)

theorem conditional_ordinary_equivalence (external : PredecessorDensity) :
    OrdinaryCollatz ↔ ArbitrarilyAccurateCertificates :=
  (CollatzDensity.conditional_ordinary_equivalence external).trans certificates_iff_density_one.symm

/-- A finite-time orbit cannot decrease faster than repeated halving. -/
theorem one_step_lower_bound (n : Nat) : n ≤ 2 * H n := by
  unfold H
  split <;> omega

theorem orbit_lower_bound (h n : Nat) : n ≤ 2 ^ h * orbit h n := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hm := Nat.mul_le_mul_left (2 ^ h) (one_step_lower_bound (orbit h n))
    calc
      n ≤ 2 ^ h * orbit h n := ih
      _ ≤ 2 ^ h * (2 * H (orbit h n)) := hm
      _ = 2 ^ (h + 1) * orbit (h + 1) n := by
        simp [Nat.pow_succ, Nat.mul_assoc]

theorem finite_time_size_bound {h n : Nat} (hh : reachesWithin h n = true) :
    n ≤ 2 ^ h := by
  obtain ⟨j, hj, ht⟩ := (reachesWithin_iff h n).mp hh
  have hb := orbit_lower_bound j n
  rw [ht, Nat.mul_one] at hb
  exact Nat.le_trans hb (Nat.pow_le_pow_right (by decide) hj)

/-- A coarse explicit bound on the number of P-parameters certifiable at fixed time. -/
def capacity (h : Nat) : Nat := 2 ^ h / 768 + 1

theorem parameter_below_capacity {h t : Nat} (hh : reachesWithin h (P t) = true) :
    t < capacity h := by
  have hb := finite_time_size_bound hh
  have hm : t * 768 ≤ 2 ^ h := by unfold P at hb; omega
  have hd := (Nat.le_div_iff_mul_le (show 0 < 768 by decide)).mpr hm
  unfold capacity
  omega

theorem count_bool_eq (p : Nat → Bool) (X : Nat) :
    count (fun n => p n = true) X = (List.range X).countP p := by
  classical
  unfold count members
  rw [← List.countP_eq_length_filter]
  apply List.countP_congr
  intro n _
  simp

theorem certified_count_bound (h X : Nat) :
    (List.range X).countP (fun t => reachesWithin h (P t)) ≤ capacity h := by
  rw [← count_bool_eq]
  have hh : count (fun t => reachesWithin h (P t) = true) X ≤
      count (fun _ => True) (capacity h) := by
    apply count_inject (fun t => t)
    · intro t _ ht
      exact ⟨parameter_below_capacity ht, trivial⟩
    · intros; assumption
  exact Nat.le_trans hh (count_le _ _)

theorem certified_unresolved_partition (h X : Nat) :
    (List.range X).countP (fun t => reachesWithin h (P t)) + unresolved h X = X := by
  have hh := List.length_eq_countP_add_countP
    (fun t => reachesWithin h (P t)) (l := List.range X)
  simpa [unresolved] using hh.symm

/-- Fixed time leaves all but finitely many progression inputs unresolved. -/
theorem fixed_budget_obstruction (h X : Nat) : X ≤ unresolved h X + capacity h := by
  have hh := certified_count_bound h X
  have hp := certified_unresolved_partition h X
  omega

theorem certificate_budget_inequality {q X h : Nat} (hc : Certificate q X h) :
    (q - 1) * X < q * capacity h := by
  obtain ⟨hq, _, hh⟩ := hc
  have hb := Nat.mul_le_mul_left q (fixed_budget_obstruction h X)
  have he : q - 1 + 1 = q := by omega
  rw [Nat.mul_add] at hb
  have hs : (q - 1) * X + X = q * X := by
    calc
      (q - 1) * X + X = (q - 1 + 1) * X := by rw [Nat.add_mul, Nat.one_mul]
      _ = q * X := by rw [he]
  omega

/-- In a family of ever more accurate certificates, the time budget must grow. -/
theorem certificate_requires_growing_budget {q X h : Nat}
    (hc : Certificate q X h) (hq : 2 ≤ q) : q < 2 * capacity h := by
  obtain ⟨_, hqX, hh⟩ := hc
  have hm := Nat.mul_le_mul_right (unresolved h X) hq
  have hb := fixed_budget_obstruction h X
  omega

/-- Under the external input, a bad input leaves a uniform positive frontier at every time budget. -/
theorem counterexample_uniform_frontier (external : PredecessorDensity)
    {n : Nat} (hn : Bad n) :
    ∃ c, 0 < c ∧ ∃ X₀, ∀ X, X₀ ≤ X → ∀ h, X ≤ c * unresolved h X := by
  obtain ⟨c, hc, X₀, hX₀⟩ := counterexample_forces_progression_density external hn
  refine ⟨c, hc, X₀, ?_⟩
  intro X hX h
  exact Nat.le_trans (hX₀ X hX) (Nat.mul_le_mul_left c (bad_count_le_unresolved h X))

theorem counterexample_forbids_one_accuracy (external : PredecessorDensity)
    {n : Nat} (hn : Bad n) :
    ∃ q, 0 < q ∧ ∀ X h, ¬ Certificate q X h := by
  obtain ⟨c, hc, X₀, hh⟩ := counterexample_uniform_frontier external hn
  refine ⟨c + X₀, by omega, ?_⟩
  intro X h hcert
  obtain ⟨_, hX, hs⟩ := hcert
  have hb := hh X (by omega) h
  have hm := Nat.mul_le_mul_right (unresolved h X) (show c ≤ c + X₀ by omega)
  omega

/-- A concrete finite instance, certified by Lean's kernel. -/
theorem first_64_parameters : unresolved 169 64 = 0 := by decide +kernel

theorem sample_accuracy (q : Nat) (hq : 0 < q) (hb : q ≤ 64) : Certificate q 64 169 := by
  exact ⟨hq, hb, by rw [first_64_parameters]; simp⟩

end FiniteFrontier
