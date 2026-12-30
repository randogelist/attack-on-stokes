import Std

/-!
Actual ordinary-Collatz square-root restart geometry, using only Lean's
standard library. Zero is the absorbing failure marker; one stays fixed.
All theorem premises below are arithmetic facts about the defined objects.
-/

set_option autoImplicit false

namespace CollatzNativeGeometry

def C (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1

def iterate (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterate f k (f n)

theorem iterate_zero (f : Nat → Nat) (n : Nat) : iterate f 0 n = n := rfl

theorem iterate_succ_first (f : Nat → Nat) (k n : Nat) :
    iterate f (k + 1) n = iterate f k (f n) := rfl

theorem iterate_succ_last (f : Nat → Nat) (k n : Nat) :
    iterate f (k + 1) n = f (iterate f k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact ih (f n)

theorem iterate_add (f : Nat → Nat) (a b n : Nat) :
    iterate f (a + b) n = iterate f b (iterate f a n) := by
  induction a generalizing n with
  | zero => simp only [Nat.zero_add, iterate]
  | succ a ih => simpa only [Nat.succ_add, iterate] using ih (f n)

def Good (n : Nat) : Prop := ∃ k : Nat, iterate C k n = 1
def Bad (n : Nat) : Prop := 0 < n ∧ ¬ Good n
def Collatz : Prop := ∀ n : Nat, 0 < n → Good n
def Predecessor (c n : Nat) : Prop := 0 < n ∧ ∃ t : Nat, iterate C t n = c

theorem C_POS {n : Nat} (hn : 0 < n) : 0 < C n := by
  unfold C
  split <;> omega

theorem ITERATE_POS (k : Nat) {n : Nat} (hn : 0 < n) :
    0 < iterate C k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih (C_POS hn)

theorem GOOD_ONE : Good 1 := ⟨0, rfl⟩

theorem GOOD_BACKWARD {n m : Nat} (hHit : ∃ t, iterate C t n = m)
    (hm : Good m) : Good n := by
  obtain ⟨t, ht⟩ := hHit
  obtain ⟨k, hk⟩ := hm
  exact ⟨t + k, by rw [iterate_add, ht, hk]⟩

theorem GOOD_FORWARD_STEP {n : Nat} (hn : Good n) : Good (C n) := by
  obtain ⟨k, hk⟩ := hn
  cases k with
  | zero =>
      have hn1 : n = 1 := hk
      subst n
      exact ⟨2, rfl⟩
  | succ k => exact ⟨k, hk⟩

theorem GOOD_FORWARD (k : Nat) {n : Nat} (hn : Good n) :
    Good (iterate C k n) := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih (GOOD_FORWARD_STEP hn)

theorem PREDECESSORS_OF_BAD_ARE_BAD {c n : Nat}
    (hc : Bad c) (hn : Predecessor c n) : Bad n := by
  refine ⟨hn.1, ?_⟩
  intro hGood
  obtain ⟨t, ht⟩ := hn.2
  have h := GOOD_FORWARD t hGood
  rw [ht] at h
  exact hc.2 h

theorem least_exists {P : Nat → Prop} (hP : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  classical
  obtain ⟨n, hn⟩ := hP
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hSmall : ∃ m, m < n ∧ P m
      · obtain ⟨m, hmn, hm⟩ := hSmall
        exact ih m hmn hm
      · exact ⟨n, hn, fun m hm hp => hSmall ⟨m, hm, hp⟩⟩

noncomputable def leastWitness {P : Nat → Prop} (hP : ∃ n, P n) : Nat :=
  Classical.choose (least_exists hP)

theorem least_spec {P : Nat → Prop} (hP : ∃ n, P n) : P (leastWitness hP) :=
  (Classical.choose_spec (least_exists hP)).1

theorem least_min {P : Nat → Prop} (hP : ∃ n, P n) {m : Nat}
    (hm : m < leastWitness hP) : ¬ P m :=
  (Classical.choose_spec (least_exists hP)).2 m hm

theorem least_le {P : Nat → Prop} (hP : ∃ n, P n) {m : Nat}
    (hm : P m) : leastWitness hP ≤ m := by
  apply Classical.byContradiction
  intro h
  exact least_min hP (by omega) hm

def HasCrossing (n : Nat) : Prop := ∃ t, (iterate C t n) ^ 2 ≤ n

noncomputable def J (n : Nat) : Nat := by
  classical
  exact if n ≤ 1 then n else
    if hc : HasCrossing n then iterate C (leastWitness hc) n else 0

@[simp] theorem J_zero : J 0 = 0 := by simp [J]
@[simp] theorem J_one : J 1 = 1 := by simp [J]

theorem J_eq_iter {n : Nat} (hn : 1 < n) (hc : HasCrossing n) :
    J n = iterate C (leastWitness hc) n := by
  classical
  simp [J, Nat.not_le_of_gt hn, hc]

theorem crossing_of_J_ne_zero {n : Nat} (hn : 1 < n) (hj : J n ≠ 0) :
    HasCrossing n := by
  classical
  apply Classical.byContradiction
  intro hc
  exact hj (by simp [J, Nat.not_le_of_gt hn, hc])

theorem J_ne_zero_of_crossing {n : Nat} (hn : 1 < n) (hc : HasCrossing n) :
    J n ≠ 0 := by
  rw [J_eq_iter hn hc]
  exact Nat.ne_of_gt (ITERATE_POS _ (by omega))

theorem J_orbit {n : Nat} (hn : 0 < n) (hj : J n ≠ 0) :
    ∃ t, iterate C t n = J n := by
  by_cases h1 : n = 1
  · subst n
    exact ⟨0, by simp [iterate]⟩
  · have hgt : 1 < n := by omega
    have hc := crossing_of_J_ne_zero hgt hj
    exact ⟨leastWitness hc, (J_eq_iter hgt hc).symm⟩

theorem nat_lt_square {n : Nat} (hn : 1 < n) : n < n ^ 2 := by
  have h := Nat.mul_lt_mul_of_pos_right hn (by omega : 0 < n)
  simpa only [Nat.one_mul, Nat.pow_two] using h

theorem successful_restart {n : Nat} (hn : 1 < n) (hj : J n ≠ 0) :
    0 < J n ∧ (J n) ^ 2 ≤ n ∧ n < 4 * (J n) ^ 2 ∧ J n < n := by
  have hc := crossing_of_J_ne_zero hn hj
  have heq := J_eq_iter hn hc
  have hpos : 0 < J n := by rw [heq]; exact ITERATE_POS _ (by omega)
  have hsq : (J n) ^ 2 ≤ n := by rw [heq]; exact least_spec hc
  have ht : 0 < leastWitness hc := by
    apply Classical.byContradiction
    intro h
    have hz : leastWitness hc = 0 := by omega
    have hh := least_spec hc
    rw [hz, iterate_zero] at hh
    exact Nat.not_le_of_gt (nat_lt_square hn) hh
  let k := leastWitness hc - 1
  have hk : leastWitness hc = k + 1 := by omega
  have hprev : n < (iterate C k n) ^ 2 := by
    have hmin := least_min hc (show k < leastWitness hc by omega)
    omega
  have hstep : J n = C (iterate C k n) := by rw [heq, hk, iterate_succ_last]
  have heven : iterate C k n % 2 = 0 := by
    apply Classical.byContradiction
    intro ho
    have hodd : J n = 3 * iterate C k n + 1 := by
      simpa only [C, if_neg ho] using hstep
    have hle : iterate C k n ≤ J n := by omega
    have hsquares := Nat.pow_le_pow_left hle 2
    omega
  have hdouble : iterate C k n = 2 * J n := by
    have hh : J n = iterate C k n / 2 := by
      simpa only [C, if_pos heven] using hstep
    omega
  have hupper : n < 4 * (J n) ^ 2 := by
    rw [hdouble] at hprev
    have hid : (2 * J n) ^ 2 = 4 * (J n) ^ 2 := by grind
    rw [hid] at hprev
    exact hprev
  have hlt : J n < n := by
    apply Classical.byContradiction
    intro h
    have hle : n ≤ J n := by omega
    have horder := Nat.pow_le_pow_left hle 2
    have hnn := nat_lt_square hn
    omega
  exact ⟨hpos, hsq, hupper, hlt⟩

theorem bad_gt_one {n : Nat} (hn : Bad n) : 1 < n := by
  have hne : n ≠ 1 := by intro h; subst n; exact hn.2 GOOD_ONE
  have hp := hn.1
  omega

theorem bad_of_failure {n : Nat} (hn : 1 < n) (hf : J n = 0) : Bad n := by
  refine ⟨by omega, ?_⟩
  intro hGood
  obtain ⟨t, ht⟩ := hGood
  have hc : HasCrossing n := ⟨t, by rw [ht]; omega⟩
  exact J_ne_zero_of_crossing hn hc hf

theorem bad_restart {n : Nat} (hn : Bad n) (hj : J n ≠ 0) : Bad (J n) := by
  have hs := successful_restart (bad_gt_one hn) hj
  refine ⟨hs.1, ?_⟩
  intro hGood
  exact hn.2 (GOOD_BACKWARD (J_orbit hn.1 hj) hGood)

noncomputable def jiter (k n : Nat) : Nat := iterate J k n

def absorbed (k n : Nat) : Prop := 0 < n ∧ jiter k n = 0

theorem jiter_zero (n : Nat) : jiter 0 n = n := rfl

theorem jiter_succ (k n : Nat) : jiter (k + 1) n = jiter k (J n) := rfl

@[simp] theorem jiter_zero_start (k : Nat) : jiter k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [jiter_succ, J_zero] using ih

@[simp] theorem jiter_one_start (k : Nat) : jiter k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [jiter_succ, J_one] using ih

theorem ABSORBED_BAD {k n : Nat} (hA : absorbed k n) : Bad n := by
  induction k generalizing n with
  | zero => exact False.elim (by have hz : n = 0 := hA.2; have hp := hA.1; omega)
  | succ k ih =>
      by_cases hj : J n = 0
      · have hgt : 1 < n := by
          have hn1 : n ≠ 1 := by intro h; subst n; simp at hj
          have hp := hA.1
          omega
        exact bad_of_failure hgt hj
      · have hJ : Bad (J n) := ih ⟨Nat.pos_of_ne_zero hj, hA.2⟩
        refine ⟨hA.1, ?_⟩
        intro hg
        obtain ⟨t, ht⟩ := J_orbit hA.1 hj
        have hgoodJ := GOOD_FORWARD t hg
        rw [ht] at hgoodJ
        exact hJ.2 hgoodJ

theorem BAD_HAS_ABSORPTION {n : Nat} (hn : Bad n) : ∃ k, absorbed k n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hj : J n = 0
      · exact ⟨1, hn.1, by simpa only [jiter_succ, jiter_zero] using hj⟩
      · have hs := successful_restart (bad_gt_one hn) hj
        obtain ⟨k, hk⟩ := ih (J n) hs.2.2.2 (bad_restart hn hj)
        exact ⟨k + 1, hn.1, hk.2⟩

theorem ABSORBED_IFF_BAD (n : Nat) : (∃ k, absorbed k n) ↔ Bad n :=
  ⟨fun ⟨_, h⟩ => ABSORBED_BAD h, BAD_HAS_ABSORPTION⟩

theorem bad_ge_five {n : Nat} (hn : Bad n) : 5 ≤ n := by
  have hgt := bad_gt_one hn
  apply Classical.byContradiction
  intro hsmall
  have hcases : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  cases hcases with
  | inl h2 => subst n; exact hn.2 ⟨1, rfl⟩
  | inr hcases =>
      cases hcases with
      | inl h3 => subst n; exact hn.2 ⟨7, rfl⟩
      | inr h4 => subst n; exact hn.2 ⟨2, rfl⟩

/-- The exact event of reaching a genuine terminal failure at depth i.
The guard five agrees with the uploaded first-passage partition. -/
def failureLayer (i n : Nat) : Prop :=
  0 < n ∧ 5 ≤ jiter i n ∧ J (jiter i n) = 0

theorem jiter_succ_last (k n : Nat) :
    jiter (k + 1) n = J (jiter k n) := iterate_succ_last J k n

theorem jiter_add (a b n : Nat) :
    jiter (a + b) n = jiter b (jiter a n) := iterate_add J a b n

theorem KILLED_PERSISTS {i k n : Nat} (hik : i ≤ k) (hi : jiter i n = 0) :
    jiter k n = 0 := by
  have heq : k = i + (k - i) := (Nat.add_sub_of_le hik).symm
  rw [heq, jiter_add, hi, jiter_zero_start]

/-- Absorption expressed as a killed iterate equals the original finite
union of first-failure layers; this is a definition bridge, not an input. -/
theorem ABSORBED_IFF_FIRST_FAILURE (k n : Nat) :
    absorbed k n ↔ ∃ i, i < k ∧ failureLayer i n := by
  constructor
  · intro hA
    induction k generalizing n with
    | zero =>
        have hz : n = 0 := hA.2
        have hp := hA.1
        omega
    | succ k ih =>
        by_cases hj : J n = 0
        · exact ⟨0, by omega, hA.1, bad_ge_five (ABSORBED_BAD hA), hj⟩
        · obtain ⟨i, hik, hi⟩ := ih (J n) ⟨Nat.pos_of_ne_zero hj, hA.2⟩
          exact ⟨i + 1, by omega, hA.1, hi.2.1, hi.2.2⟩
  · intro h
    obtain ⟨i, hik, hi⟩ := h
    refine ⟨hi.1, ?_⟩
    have hz : jiter (i + 1) n = 0 := by
      rw [jiter_succ_last]
      exact hi.2.2
    exact KILLED_PERSISTS (by omega) hz

theorem PREDECESSOR_TARGET_POS {c n : Nat} (hn : Predecessor c n) : 0 < c := by
  obtain ⟨t, ht⟩ := hn.2
  have hp := ITERATE_POS t hn.1
  rw [ht] at hp
  exact hp

/-- If the target is below the square-root threshold, first passage is
encountered no later than the target, so the target remains a predecessor
target after restarting. -/
theorem PREDECESSOR_AFTER_CROSSING {c n : Nat}
    (hn : Predecessor c n) (hgt : 1 < n) (hcn : c ^ 2 ≤ n) :
    Predecessor c (J n) := by
  obtain ⟨t, ht⟩ := hn.2
  have hc : HasCrossing n := ⟨t, by rw [ht]; exact hcn⟩
  have hj := J_ne_zero_of_crossing hgt hc
  have hle : leastWitness hc ≤ t := least_le hc (by rw [ht]; exact hcn)
  refine ⟨Nat.pos_of_ne_zero hj, t - leastWitness hc, ?_⟩
  rw [J_eq_iter hgt hc, ← iterate_add, Nat.add_sub_of_le hle, ht]

/-- A strengthened finite support estimate. The two cases say that a target
is either already above the source square-root threshold, or persists after
one genuine first-passage restart. -/
theorem BASIN_EARLY_STRONG_BOUND {c k n : Nat}
    (hn : Predecessor c n) (hA : absorbed k n) :
    4 * n < (2 * c) ^ (2 ^ k) := by
  induction k generalizing n with
  | zero =>
      have hz : n = 0 := hA.2
      have hp := hn.1
      omega
  | succ k ih =>
      have hgt : 1 < n := bad_gt_one (ABSORBED_BAD hA)
      have hcpos : 0 < c := PREDECESSOR_TARGET_POS hn
      by_cases hcn : c ^ 2 ≤ n
      · have hPred := PREDECESSOR_AFTER_CROSSING hn hgt hcn
        have hj : J n ≠ 0 := Nat.ne_of_gt hPred.1
        have hs := successful_restart hgt hj
        have hAj : absorbed k (J n) := ⟨hPred.1, hA.2⟩
        have hIH := ih hPred hAj
        have hbase : 0 < (2 * c) ^ (2 ^ k) := Nat.pow_pos (by omega)
        have hSq := Nat.mul_lt_mul_of_lt_of_le hIH (Nat.le_of_lt hIH) hbase
        have hFour := Nat.mul_lt_mul_of_pos_left hs.2.2.1 (by decide : 0 < 4)
        have hId : 4 * (4 * (J n) ^ 2) = (4 * J n) * (4 * J n) := by grind
        rw [hId] at hFour
        have hPow : (2 * c) ^ (2 ^ (k + 1)) =
            (2 * c) ^ (2 ^ k) * (2 * c) ^ (2 ^ k) := by
          rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_two]
        rw [hPow]
        exact Nat.lt_trans hFour hSq
      · have hnsmall : n < c ^ 2 := by omega
        have hFour := Nat.mul_lt_mul_of_pos_left hnsmall (by decide : 0 < 4)
        have hId : 4 * c ^ 2 = (2 * c) ^ 2 := by grind
        rw [hId] at hFour
        have hExp : 2 ≤ 2 ^ (k + 1) := by
          have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
          rw [Nat.pow_succ]
          omega
        exact Nat.lt_of_lt_of_le hFour
          (Nat.pow_le_pow_right (by omega : 0 < 2 * c) hExp)

theorem BASIN_EARLY_SIZE_BOUND {c k n : Nat}
    (hn : Predecessor c n) (hA : absorbed k n) :
    n < (2 * c) ^ (2 ^ k) := by
  have h := BASIN_EARLY_STRONG_BOUND hn hA
  omega

end CollatzNativeGeometry
