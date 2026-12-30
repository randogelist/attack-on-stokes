import FrontierArchive.LayerGeometry.Dagger.Restart

/-!
The actual square-root restart partitions the bad set into terminal-root basins.
All declarations in this file are theorems from the arithmetic restart; there
are no additional hypotheses on its dynamics.  The value 0 represents dagger.
This source is prepared for the user's native Windows Lean compiler.
-/

namespace CollatzDagger

noncomputable def jiter : ℕ → ℕ → ℕ
  | 0, n => n
  | d + 1, n => jiter d (J n)

@[simp] theorem jiter_zero (n : ℕ) : jiter 0 n = n := rfl

theorem jiter_succ (d n : ℕ) :
    jiter (d + 1) n = jiter d (J n) := rfl

@[simp] theorem jiter_zero_start (d : ℕ) : jiter d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simpa only [jiter_succ, J_zero] using ih

@[simp] theorem jiter_one_start (d : ℕ) : jiter d 1 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simpa only [jiter_succ, J_one] using ih

theorem jiter_add (a b n : ℕ) :
    jiter (a + b) n = jiter b (jiter a n) := by
  induction a generalizing n with
  | zero => simp only [Nat.zero_add, jiter_zero]
  | succ a ih =>
      simpa only [Nat.succ_add, jiter_succ] using ih (J n)

def isFailure (r : ℕ) : Prop := 5 ≤ r ∧ J r = 0

def fibre (r d n : ℕ) : Prop := 0 < n ∧ jiter d n = r

def basin (r n : ℕ) : Prop := ∃ d : ℕ, fibre r d n

theorem failure_bad {r : ℕ} (hr : isFailure r) : Bad r :=
  bad_of_failure (by have := hr.1; omega) hr.2

theorem jiter_nontrivial_input {d n r : ℕ}
    (hr : 5 ≤ r) (h : jiter d n = r) : 1 < n := by
  by_contra hn
  have hsmall : n = 0 ∨ n = 1 := by omega
  rcases hsmall with hzero | hone
  · subst n
    rw [jiter_zero_start] at h
    omega
  · subst n
    rw [jiter_one_start] at h
    omega

theorem restart_ne_zero_of_terminal {d n r : ℕ}
    (hr : 5 ≤ r) (h : jiter (d + 1) n = r) : J n ≠ 0 := by
  intro hz
  rw [jiter_succ, hz, jiter_zero_start] at h
  omega

theorem jiter_orbit {d n r : ℕ}
    (hr : 5 ≤ r) (h : jiter d n = r) :
    ∃ t : ℕ, JointCollatz.iter t n = r := by
  induction d generalizing n with
  | zero => exact ⟨0, h⟩
  | succ d ih =>
      have hn : 0 < n := lt_trans (by omega : 0 < 1)
        (jiter_nontrivial_input hr h)
      have hj : J n ≠ 0 := restart_ne_zero_of_terminal hr h
      rcases J_orbit hn hj with ⟨a, ha⟩
      rcases ih (n := J n) h with ⟨b, hb⟩
      refine ⟨a + b, ?_⟩
      rw [JointCollatz.iter_add, ha, hb]

theorem bad_of_fibre {r d n : ℕ}
    (hr : isFailure r) (hn : fibre r d n) : Bad n := by
  refine ⟨hn.1, ?_⟩
  intro hgood
  rcases jiter_orbit hr.1 hn.2 with ⟨t, ht⟩
  have hgoodr : JointCollatz.Reaches r := by
    rw [← ht]
    exact (JointCollatz.reaches_iter_iff t n).mpr hgood
  exact (failure_bad hr).2 hgoodr

theorem bad_has_terminal {n : ℕ} (hn : Bad n) :
    ∃ d r : ℕ, isFailure r ∧ fibre r d n := by
  revert hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hj : J n = 0
      · exact ⟨0, n, ⟨by have := bad_gt_four hn; omega, hj⟩,
          hn.1, rfl⟩
      · have hs := successful_restart (bad_gt_one hn) hj
        rcases ih (J n) hs.2.2.2 (bad_restart hn hj) with
          ⟨d, r, hr, hfr⟩
        exact ⟨d + 1, r, hr, hn.1, hfr.2⟩

theorem bad_iff_exists_basin (n : ℕ) :
    Bad n ↔ ∃ r : ℕ, isFailure r ∧ basin r n := by
  constructor
  · intro hn
    rcases bad_has_terminal hn with ⟨d, r, hr, hfr⟩
    exact ⟨r, hr, d, hfr⟩
  · rintro ⟨r, hr, d, hfr⟩
    exact bad_of_fibre hr hfr

/-- A start cannot reach two different positive terminal roots, or reach its
terminal root at two different depths. Dagger is absorbing. -/
theorem terminal_unique {n d e r s : ℕ}
    (hr : isFailure r) (hs : isFailure s)
    (hdr : jiter d n = r) (hes : jiter e n = s) :
    d = e ∧ r = s := by
  induction d generalizing n e with
  | zero =>
      change n = r at hdr
      subst n
      cases e with
      | zero => exact ⟨rfl, hes⟩
      | succ e =>
          have hz : 0 = s := by
            simpa only [jiter_succ, hr.2, jiter_zero_start] using hes
          have := hs.1
          omega
  | succ d ih =>
      cases e with
      | zero =>
          change n = s at hes
          subst n
          have hz : 0 = r := by
            simpa only [jiter_succ, hs.2, jiter_zero_start] using hdr
          have := hr.1
          omega
      | succ e =>
          have hh := ih (n := J n) (e := e) hdr hes
          exact ⟨congrArg Nat.succ hh.1, hh.2⟩

theorem basin_disjoint {r s n : ℕ}
    (hr : isFailure r) (hs : isFailure s)
    (hnr : basin r n) (hns : basin s n) : r = s := by
  rcases hnr with ⟨d, hd⟩
  rcases hns with ⟨e, he⟩
  exact (terminal_unique hr hs hd.2 he.2).2

theorem orbitMin_of_terminal {d n r : ℕ}
    (hr : 5 ≤ r) (h : jiter d n = r) :
    orbitMin r = orbitMin n := by
  induction d generalizing n with
  | zero => simpa only [jiter_zero] using congrArg orbitMin h.symm
  | succ d ih =>
      have hn : 0 < n := by
        have := jiter_nontrivial_input hr h
        omega
      have hj := restart_ne_zero_of_terminal hr h
      exact (ih (n := J n) h).trans (orbitMin_J hn hj)

theorem terminal_lt_orbitMin_sq {r d n : ℕ}
    (hr : isFailure r) (h : fibre r d n) :
    r < (orbitMin n) ^ 2 := by
  have hroot := failure_lt_orbitMin_sq
    (by have := hr.1; omega : 1 < r) hr.2
  rw [orbitMin_of_terminal hr.1 h.2] at hroot
  exact hroot

/-- A predecessor of one bad target is localized to finitely many failure roots.
This statement uses no density assumption. -/
theorem predecessor_localization {n c : ℕ}
    (hc : Bad c) (hn : 0 < n)
    (hhit : ∃ t : ℕ, JointCollatz.iter t n = c) :
    ∃ r : ℕ, isFailure r ∧ r < c ^ 2 ∧ basin r n := by
  have hbad : Bad n := by
    refine ⟨hn, ?_⟩
    intro hgood
    rcases hhit with ⟨t, ht⟩
    have hgoodc : JointCollatz.Reaches c := by
      rw [← ht]
      exact (JointCollatz.reaches_iter_iff t n).mpr hgood
    exact hc.2 hgoodc
  rcases bad_has_terminal hbad with ⟨d, r, hr, hfr⟩
  have hroot := terminal_lt_orbitMin_sq hr hfr
  have hm : orbitMin n ≤ c := orbitMin_le_of_hit hhit
  have hsq : (orbitMin n) ^ 2 ≤ c ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hm hm
  exact ⟨r, hr, lt_of_lt_of_le hroot hsq, d, hfr⟩

/-- Iterating the exact square-root crossing inequalities yields the scale band.
The upper bound is intentionally non-strict so that depth zero is included. -/
theorem terminal_band {d n r : ℕ}
    (hr : 5 ≤ r) (h : jiter d n = r) :
    r ^ (2 ^ d) ≤ n ∧ 4 * n ≤ (4 * r) ^ (2 ^ d) := by
  induction d generalizing n with
  | zero =>
      change n = r at h
      subst n
      simp
  | succ d ih =>
      have hn := jiter_nontrivial_input hr h
      have hj := restart_ne_zero_of_terminal hr h
      have hs := successful_restart hn hj
      have hi := ih (n := J n) h
      have hlower : (r ^ (2 ^ d)) ^ 2 ≤ (J n) ^ 2 := by
        simpa only [pow_two] using Nat.mul_le_mul hi.1 hi.1
      have hupper : (4 * J n) ^ 2 ≤ ((4 * r) ^ (2 ^ d)) ^ 2 := by
        simpa only [pow_two] using Nat.mul_le_mul hi.2 hi.2
      have hexp : 2 ^ (d + 1) = 2 ^ d * 2 := by rw [pow_succ]
      simp only [hexp, pow_mul]
      constructor
      · exact hlower.trans hs.2.1
      · nlinarith [hs.2.2.1]

theorem fibre_band {r d n : ℕ}
    (hr : isFailure r) (h : fibre r d n) :
    r ^ (2 ^ d) ≤ n ∧ 4 * n ≤ (4 * r) ^ (2 ^ d) :=
  terminal_band hr.1 h.2

end CollatzDagger
