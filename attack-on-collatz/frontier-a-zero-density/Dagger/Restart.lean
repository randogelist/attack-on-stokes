import Framework.JointDynamics

/-!
Actual first square-root restart for the ordinary Collatz map.
The value `0` encodes failure; `1` is kept fixed separately.  No analytic
or literature assumption occurs in this file.  This source is prepared
for the user's native Windows Lean compiler; it has not been compiled here.
-/

namespace CollatzDagger

open JointCollatz

def Bad (n : ℕ) : Prop := 0 < n ∧ ¬ JointCollatz.Reaches n

def HasCrossing (n : ℕ) : Prop :=
  ∃ t : ℕ, (JointCollatz.iter t n) ^ 2 ≤ n

noncomputable def J (n : ℕ) : ℕ := by
  classical
  exact if n ≤ 1 then n else
    if hc : HasCrossing n then JointCollatz.iter (Nat.find hc) n else 0

@[simp] theorem J_zero : J 0 = 0 := by simp [J]

@[simp] theorem J_one : J 1 = 1 := by simp [J]

theorem J_eq_iter {n : ℕ} (hn : 1 < n) (hc : HasCrossing n) :
    J n = JointCollatz.iter (Nat.find hc) n := by
  classical
  simp [J, Nat.not_le.mpr hn, hc]

theorem crossing_of_J_ne_zero {n : ℕ} (hn : 1 < n)
    (hj : J n ≠ 0) : HasCrossing n := by
  classical
  by_contra hc
  exact hj (by simp [J, Nat.not_le.mpr hn, hc])

theorem J_ne_zero_of_crossing {n : ℕ} (hn : 1 < n)
    (hc : HasCrossing n) : J n ≠ 0 := by
  rw [J_eq_iter hn hc]
  exact Nat.ne_of_gt (JointCollatz.iter_pos _ (by omega))

theorem J_eq_zero_iff_no_crossing {n : ℕ} (hn : 1 < n) :
    J n = 0 ↔ ¬ HasCrossing n := by
  classical
  constructor
  · intro hj hc
    exact J_ne_zero_of_crossing hn hc hj
  · intro hc
    simp [J, Nat.not_le.mpr hn, hc]

theorem J_orbit {n : ℕ} (hn : 0 < n) (hj : J n ≠ 0) :
    ∃ t : ℕ, JointCollatz.iter t n = J n := by
  by_cases h1 : n = 1
  · subst n
    exact ⟨0, by simp⟩
  · have hgt : 1 < n := by omega
    have hc := crossing_of_J_ne_zero hgt hj
    exact ⟨Nat.find hc, (J_eq_iter hgt hc).symm⟩

/-- The strict lower crossing bound comes from the actual halving step. -/
theorem successful_restart {n : ℕ} (hn : 1 < n) (hj : J n ≠ 0) :
    0 < J n ∧ (J n) ^ 2 ≤ n ∧ n < 4 * (J n) ^ 2 ∧ J n < n := by
  classical
  have hc := crossing_of_J_ne_zero hn hj
  have heq := J_eq_iter hn hc
  have hpos : 0 < J n := by
    rw [heq]
    exact JointCollatz.iter_pos _ (by omega)
  have hsq : (J n) ^ 2 ≤ n := by
    rw [heq]
    exact Nat.find_spec hc
  have ht : 0 < Nat.find hc := by
    by_contra h
    have hz : Nat.find hc = 0 := by omega
    have hh := Nat.find_spec hc
    rw [hz, JointCollatz.iter_zero] at hh
    nlinarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  have hprev : n < (JointCollatz.iter k n) ^ 2 := by
    have hmin := Nat.find_min hc (show k < Nat.find hc by omega)
    exact Nat.lt_of_not_ge hmin
  have hstep : J n = JointCollatz.step (JointCollatz.iter k n) := by
    rw [heq, hk, JointCollatz.iter_succ_last]
  have heven : JointCollatz.iter k n % 2 = 0 := by
    by_contra ho
    have hh : J n = 3 * JointCollatz.iter k n + 1 := by
      simpa [JointCollatz.step, PoincareSecond.ordinaryCollatz,
          PoincareSecond.iterateMap]
      simpas ing hstep
    rw [hh] at hsq
    nlinarith
  have hdouble : JointCollatz.iter k n = 2 * J n := by
    have hh : J n = JointCollatz.iter k n / 2 := by
      simpa [JointCollatz.step, PoincareSecond.ordinaryCollatz, heven] using hstep
    omega
  have hupper : n < 4 * (J n) ^ 2 := by
    rw [hdouble] at hprev
    nlinarith [hprev]
  have hlt : J n < n := by
    by_contra h
    have hle : n ≤ J n := by omega
    nlinarith
  exact ⟨nprop,_hsq, hupper, hlt⟩

theorem bad_gt_one {n : ℕ} (hn : Bad n) : 1 < n := by
  rcases hn with ⟨hpos, hbad⟩
  by_contra h
  have heq : n = 1 := by omega
  subst n
  exact hbad JointCollatz.reaches_one

theorem reaches_two : JointCollatz.Reaches 2 := ⟨1, rfl⟩

theorem reaches_three : JointCollatz.Reaches 3 := ⟨7, rfl⟩

theorem reaches_four : JointCollatz.Reaches 4 := ⟨2, rfl⟩

theorem bad_gt_four {n : ℕ} (hn : Bad n) : 4 < n := by
  have hgt := bad_gt_one hn
  by_contra h
  have hs : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hs with h2 | h3 | h4
  · subst n
    exact hn.2 reaches_two
  · subst n
    exact hn.2 reaches_three
  · subst n
    exact hn.2 reaches_four

theorem failure_ge_five {n : ℕ} (hn : Bad n) (_hf : J n = 0) :
    5 ≤ n := by
  have := bad_gt_four hn
  omega

theorem bad_ge_five {n : ℕ} (hn : Bad n) : 5 ≤ n := by
  have := bad_gt_four hn
  omega

theorem bad_of_failure {n : ℕ} (hn : 1 < n) (hf : J n = 0) : Bad n := by
  refine ⟨by omega, ?_⟩
  rintro ⟨t, ht⟩
  have ht' : JointCollatz.iter t n = 1 := ht
  have hc : HasCrossing n := by
    refine ⟨t, ?_⟩
    calc
      (JointCollatz.iter t n) ^ 2 = (1 : ℕ) ^ 2 :=
        congrArg (fun v : ℕ => v ^ 2) ht'
      _ ≤ n := by omega
  exact J_ne_zero_of_crossing hn hc hf

theorem bad_restart {n : ℕ} (hn : Bad n) (hj : J n ≠ 0) : Bad (J n) := by
  obtain ⟨t, ht⟩ := J_orbit hn.1 hj
  refine ⟨?_, ?_⟩
  · rw [← ht]
    exact JointCollatz.iter_pos t hn.1
  · intro hr
    exact hn.2 (JointCollatz.reaches_of_iter_eq ht hr)

theorem J_no_failure_small {n : ℕ} (hn : 0 < n) (hsmall : n ≤ 4) :
    J n ≠ 0 := by
  by_cases h1 : n = 1
  · subst n
    simp
  · intro hf
    have hb := bad_of_failure (show 1 < n by omega) hf
    have := bad_gt_four hb
    omega

/-- The least ordinary forward-orbit value, an actual natural minimum. -/
noncomputable def orbitMin (n : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ m : ℕ, ∃ t : ℕ, JointCollatz.iter t n = m from
    ⟨n, 0, rfl⟩)

theorem orbitMin_hit (n : ℕ) :
    ∃ t : ℕ, JointCollatz.iter t n = orbitMin n := by
  classical
  exact Nat.find_spec (show ∃ m : ℕ, ∃ t : ℕ, JointCollatz.iter t n = m from
    ⟨n, 0, rfl⟩)

theorem orbitMin_le_of_hit {n m : ℕ}
    (h : ∃ t : ℕ, JointCollatz.iter t n = m) : orbitMin n ≤ m := by
  classical
  exact Nat.find_min' (show ∃ m : ℕ, ∃ t : ℕ, JointCollatz.iter t n = m from
    ⟨n, 0, rfl⟩) h

theorem orbitMin_le (n : ℕ) : orbitMin n ≤ n :=
  orbitMin_le_of_hit ⟨0, rfl⟩

theorem orbitMin_pos {n : ℕ} (hn : 0 < n) : 0 < orbitMin n := by
  obtain ⟨t, ht⟩ := orbitMin_hit n
  rw [← ht]
  exact JointCollatz.iter_pos t hn

theorem orbitMin_le_tail {n t : ℕ} :
    orbitMin n ≤ orbitMin (JointCollatz.iter t n) := by
  obtain ⟨k, hk⟩ := orbitMin_hit (JointCollatz.iter t n)
  apply orbitMin_le_of_hit
  exact ⟨t + k, by rw [JointCollatz.iter_add, hk]⟩

/-- First crossing occurs before the orbit's minimum is first encountered. -/
theorem orbitMin_J {n : ℕ} (hn : 0 < n) (hj : J n ≠ 0) :
    orbitMin (J n) = orbitMin n := by
  classical
  by_cases h1 : n = 1
  · subst n
    simp
  · have hgt : 1 < n := by omega
    have hc := crossing_of_J_ne_zero hgt hj
    have hsq := (successful_restart hgt hj).2.1
    have hminle : orbitMin n ≤ J n := orbitMin_le_of_hit (J_orbit hn hj)
    have hminsq : (orbitMin n) ^ 2 ≤ n := by
      have hm := Nat.mul_le_mul hminle hminle
      nlinarith
    obtain ⟨q, hq⟩ := orbitMin_hit n
    have hqcross : (JointCollatz.iter q n) ^ 2 ≤ n := by rw [hq]; exact hminsq
    have htq : Nat.find hc ≤ q := Nat.find_min' hc hqcross
    have hhit : ∃ k : ℕ, JointCollatz.iter k (J n) = orbitMin n := by
      refine ⟨q - Nat.find hc, ?_⟩
      have hsum : Nat.find hc + (q - Nat.find hc) = q := by omega
      rw [J_eq_iter hgt hc, ← JointCollatz.iter_add, hsum]
      exact hq
    apply Nat.le_antisymm (orbitMin_le_of_hit hhit)
    rw [J_eq_iter hgt hc]
    exact orbitMin_le_tail

theorem failure_lt_orbitMin_sq {n : ℕ} (hn : 1 < n) (hf : J n = 0) :
    n < (orbitMin n) ^ 2 := by
  by_contra h
  have hle : (orbitMin n) ^ 2 ≤ n := by omega
  obtain ⟨t, ht⟩ := orbitMin_hit n
  have hc : HasCrossing n := ⟨t, by rw [ht]; exact hle⟩
  exact J_ne_zero_of_crossing hn hc hf

end CollatzDagger
