import FrontierArchive.Density.CollatzAP
import FrontierArchive.Density.DensityCounts

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 10000

namespace CollatzDensity

open CollatzAP DensityCounts

/-- The frozen residue-763 family of C+. -/
def P (t : Nat) : Nat := 768 * t + 763

theorem p_positive (t : Nat) : 0 < P t := by unfold P; omega

theorem p_eight_steps (t : Nat) : orbit 8 (P t) = 2187 * t + 2177 := by
  have h1 : H (768 * t + 763) = 1152 * t + 1145 := by unfold H; split <;> omega
  have h2 : H (1152 * t + 1145) = 1728 * t + 1718 := by unfold H; split <;> omega
  have h3 : H (1728 * t + 1718) = 864 * t + 859 := by unfold H; split <;> omega
  have h4 : H (864 * t + 859) = 1296 * t + 1289 := by unfold H; split <;> omega
  have h5 : H (1296 * t + 1289) = 1944 * t + 1934 := by unfold H; split <;> omega
  have h6 : H (1944 * t + 1934) = 972 * t + 967 := by unfold H; split <;> omega
  have h7 : H (972 * t + 967) = 1458 * t + 1451 := by unfold H; split <;> omega
  have h8 : H (1458 * t + 1451) = 2187 * t + 2177 := by unfold H; split <;> omega
  simp only [orbit, P, h1, h2, h3, h4, h5, h6, h7, h8]

theorem pivot_add (a b n : Nat) : pivot (a + b) n = pivot a (pivot b n) := by
  induction a with
  | zero => simp [pivot]
  | succ a ih => simp [Nat.succ_add, pivot, ih]

/-- Bounded ternary lifting; the exponent is part of the conclusion. -/
theorem bounded_pivot_residue (k a n : Nat) :
    ∃ j, j < 3 ^ k ∧ pivot j n % (3 ^ k) = a % (3 ^ k) := by
  induction k with
  | zero => exact ⟨0, by decide, by simp [pivot, Nat.mod_one]⟩
  | succ k ih =>
    obtain ⟨j, hj, hr⟩ := ih
    let m := 3 ^ k
    have hm : 0 < m := Nat.pow_pos (by decide)
    have hc := ternary_residue_cover m a (pivot j n) hm hr
    have hmod : 3 ^ (k + 1) = 3 * m := by simp [m, Nat.pow_succ, Nat.mul_comm]
    rw [hmod]
    rcases hc with h0 | h1 | h2
    · exact ⟨j, by change j < m at hj; omega, h0⟩
    · refine ⟨m + j, by change j < m at hj; omega, ?_⟩
      rw [pivot_add, pivot_ternary_jump]
      exact h1
    · refine ⟨m + (m + j), by change j < m at hj; omega, ?_⟩
      rw [pivot_add, pivot_add]
      calc
        pivot m (pivot m (pivot j n)) % (3 * m)
            = (pivot m (pivot j n) + m) % (3 * m) := pivot_ternary_jump k _
        _ = (pivot m (pivot j n) % (3 * m) + m) % (3 * m) :=
          (Nat.mod_add_mod _ _ _).symm
        _ = ((pivot j n + m) % (3 * m) + m) % (3 * m) := by rw [pivot_ternary_jump]
        _ = (pivot j n + m + m) % (3 * m) := Nat.mod_add_mod _ _ _
        _ = (pivot j n + 2 * m) % (3 * m) := by congr 1; omega
        _ = a % (3 * m) := h2

theorem pivot_injective (j a b : Nat) (h : pivot j a = pivot j b) : a = b := by
  have ha := pivot_affine j a
  have hb := pivot_affine j b
  have hp : 0 < 4 ^ j := Nat.pow_pos (by decide)
  have he : 4 ^ j * a = 4 ^ j * b := by omega
  exact Nat.eq_of_mul_eq_mul_left hp he

theorem pivot_growth (j n : Nat) (hn : 0 < n) : pivot j n ≤ 5 ^ j * n := by
  induction j with
  | zero => simp [pivot]
  | succ j ih =>
    have hge := pivot_ge j n
    have hm := Nat.mul_le_mul_left 5 ih
    simp only [pivot, Nat.pow_succ]
    grind

/-- Deliberately coarse fixed growth constant; optimality is not required. -/
def growth : Nat := 5 ^ 2187

theorem growth_positive : 0 < growth := Nat.pow_pos (by decide)

theorem odd_route (n : Nat) (hn : n % 2 = 1) :
    ∃ j t, j < 2187 ∧ pivot j n = 2187 * t + 2177 ∧
      Meets n (P t) ∧ t ≤ growth * n := by
  obtain ⟨j, hj, hr⟩ := bounded_pivot_residue 7 2177 n
  change j < 2187 at hj
  change pivot j n % 2187 = 2177 at hr
  let t := pivot j n / 2187
  have he : pivot j n = 2187 * t + 2177 := by dsimp [t]; omega
  have hp : Meets (P t) (pivot j n) := by
    refine ⟨8, 0, ?_⟩
    change orbit 8 (P t) = pivot j n
    rw [p_eight_steps]
    exact he.symm
  have hg := pivot_growth j n (by omega)
  have hpow : 5 ^ j ≤ 5 ^ 2187 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hj)
  have hmul := Nat.mul_le_mul_right n hpow
  refine ⟨j, t, hj, he, meets_trans (pivot_meets j n hn) (meets_symm hp), ?_⟩
  dsimp [growth]
  omega

/-- A set invariant under orbit meeting. -/
def Invariant (p : Nat → Prop) : Prop :=
  ∀ a b, Meets a b → p a → p b

theorem odd_count_transfer {p : Nat → Prop} (hp : Invariant p) (X : Nat) :
    count (fun n => p n ∧ n % 2 = 1) X ≤
      2187 * count (fun t => p (P t)) (growth * X) := by
  apply count_branches (fun j n t => pivot j n = 2187 * t + 2177)
  · intro n hnX hpn
    obtain ⟨j, t, hj, he, hm, ht⟩ := odd_route n hpn.2
    have hlt := Nat.mul_lt_mul_of_pos_left hnX growth_positive
    exact ⟨j, t, hj, Nat.lt_of_le_of_lt ht hlt, hp n (P t) hm hpn.1, he⟩
  · intro j a b t ha hb
    exact pivot_injective j a b (ha.trans hb.symm)

theorem density_transfer {p : Nat → Prop}
    (hp : Invariant p) (hd : PositiveLower p) :
    PositiveLower (fun t => p (P t)) := by
  have hodd := positiveLower_odd hd (by
    intro n hn
    exact hp (2 * n) n ⟨1, 0, h_double n⟩ hn)
  exact positiveLower_scaled growth_positive (by decide) hodd (odd_count_transfer hp)

theorem p_in_cplus (t : Nat) : CPlus (P t) := by
  exact ⟨⟨763, 97, 55⟩, by decide +kernel, t, rfl⟩

theorem p_sufficient (n : Nat) (hn : 0 < n) : ∃ t, Meets n (P t) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n % 2 = 0
    · have hpos : 0 < n / 2 := by omega
      have hlt : n / 2 < n := by omega
      obtain ⟨t, ht⟩ := ih (n / 2) hlt hpos
      have hh : H n = n / 2 := by simp [H, he]
      exact ⟨t, meets_trans ⟨1, 0, hh⟩ ht⟩
    · obtain ⟨_, t, _, _, ht, _⟩ := odd_route n (by omega)
      exact ⟨t, ht⟩

/-- The ordinary, unaccelerated Collatz map used by the external hypothesis. -/
def C (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1

def ordinaryOrbit : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => C (ordinaryOrbit k n)

theorem ordinaryOrbit_add (a b n : Nat) :
    ordinaryOrbit (a + b) n = ordinaryOrbit a (ordinaryOrbit b n) := by
  induction a with
  | zero => simp [ordinaryOrbit]
  | succ a ih => simp only [Nat.succ_add, ordinaryOrbit, ih]

theorem ordinary_step_meets (n : Nat) : Meets n (C n) := by
  by_cases he : n % 2 = 0
  · exact ⟨1, 0, by simp [orbit, C, H, he]⟩
  · have hC : C n = 3 * n + 1 := by simp [C, he]
    have hH : H n = (3 * n + 1) / 2 := by simp [H, he]
    have hCC : H (3 * n + 1) = (3 * n + 1) / 2 := by unfold H; split <;> omega
    exact ⟨1, 1, by simp only [orbit, hC, hH, hCC]⟩

theorem ordinaryOrbit_meets (k n : Nat) : Meets n (ordinaryOrbit k n) := by
  induction k with
  | zero => exact meets_refl n
  | succ k ih => exact meets_trans ih (ordinary_step_meets _)

theorem h_ordinary_simulation (n : Nat) : ∃ k, ordinaryOrbit k n = H n := by
  by_cases he : n % 2 = 0
  · exact ⟨1, by simp [ordinaryOrbit, C, H, he]⟩
  · have hC : C n = 3 * n + 1 := by simp [C, he]
    have hCC : C (3 * n + 1) = (3 * n + 1) / 2 := by unfold C; split <;> omega
    exact ⟨2, by simp [ordinaryOrbit, hC, hCC, H, he]⟩

theorem orbit_ordinary_simulation (k n : Nat) : ∃ j, ordinaryOrbit j n = orbit k n := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨r, hr⟩ := h_ordinary_simulation (orbit k n)
    exact ⟨r + j, by rw [ordinaryOrbit_add, hj]; exact hr⟩

def OrdinaryTerminates (n : Nat) : Prop := ∃ k, ordinaryOrbit k n = 1
def OrdinaryCollatz : Prop := ∀ n, 0 < n → OrdinaryTerminates n

theorem terminates_iff_ordinary (n : Nat) : Terminates n ↔ OrdinaryTerminates n := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, hj⟩ := orbit_ordinary_simulation k n
    exact ⟨j, hj.trans hk⟩
  · rintro ⟨k, hk⟩
    have hm := ordinaryOrbit_meets k n
    rw [hk] at hm
    exact terminates_of_meets hm ⟨0, rfl⟩

theorem collatz_iff_ordinary : Collatz ↔ OrdinaryCollatz := by
  constructor
  · intro h n hn
    exact (terminates_iff_ordinary n).mp (h n hn)
  · intro h n hn
    exact (terminates_iff_ordinary n).mpr (h n hn)

theorem h_positive (n : Nat) (hn : 0 < n) : 0 < H n := by unfold H; split <;> omega

theorem orbit_positive (k n : Nat) (hn : 0 < n) : 0 < orbit k n := by
  induction k with
  | zero => exact hn
  | succ k ih => exact h_positive _ ih

theorem orbit_zero_input (k : Nat) : orbit k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [orbit, ih, H]

theorem meets_positive {a b : Nat} (hab : Meets a b) (ha : 0 < a) : 0 < b := by
  obtain ⟨j, k, hk⟩ := hab
  have hpos := orbit_positive j a ha
  by_cases hb : b = 0
  · rw [hb, orbit_zero_input] at hk
    omega
  · omega

def Bad (n : Nat) : Prop := 0 < n ∧ ¬ Terminates n

theorem bad_invariant : Invariant Bad := by
  intro a b hm ha
  exact ⟨meets_positive hm ha.1, fun hb => ha.2 (terminates_of_meets hm hb)⟩

/-- Actual ordinary predecessors, not just numbers in the same component. -/
def Predecessor (a n : Nat) : Prop := 0 < n ∧ ∃ k, ordinaryOrbit k n = a

/-- External analytic input. This proposition is an explicit argument below. -/
def PredecessorDensity : Prop :=
  ∀ a, 0 < a → a % 3 ≠ 0 → PositiveLower (Predecessor a)

/-- The remaining project-level density-one obligation, only on P's parameters. -/
def ProgressionDensityOne : Prop := UpperDensityOne (fun t => Terminates (P t))

theorem predecessor_bad {a n : Nat} (ha : Bad a) (hn : Predecessor a n) : Bad n := by
  obtain ⟨hpos, k, hk⟩ := hn
  have hm := ordinaryOrbit_meets k n
  rw [hk] at hm
  exact bad_invariant a n (meets_symm hm) ha

theorem bad_positiveLower (external : PredecessorDensity) {n : Nat} (hn : Bad n) :
    PositiveLower Bad := by
  obtain ⟨t, ht⟩ := p_sufficient n hn.1
  have hbad : Bad (P t) := bad_invariant n (P t) ht hn
  have hmod : P t % 3 ≠ 0 := by unfold P; omega
  exact positiveLower_mono (external (P t) (p_positive t) hmod)
    (fun _ hx => predecessor_bad hbad hx)

/-- A single counterexample forces a positive density of bad P-parameters. -/
theorem counterexample_forces_progression_density
    (external : PredecessorDensity) {n : Nat} (hn : Bad n) :
    PositiveLower (fun t => ¬ Terminates (P t)) := by
  exact positiveLower_mono (density_transfer bad_invariant (bad_positiveLower external hn))
    (fun _ hx => hx.2)

/-- The combined conditional closure: both open premises are visible parameters. -/
theorem conditional_collatz
    (external : PredecessorDensity) (project : ProgressionDensityOne) : Collatz := by
  intro n hn
  classical
  apply Classical.byContradiction
  intro hbad
  have hd := counterexample_forces_progression_density external ⟨hn, hbad⟩
  exact positiveLower_not_upperDensityOne hd project

theorem collatz_implies_progression_density_one (h : Collatz) : ProgressionDensityOne := by
  intro c hc X₀
  refine ⟨X₀ + 1, by omega, by omega, ?_⟩
  have hempty : members (fun t => ¬ Terminates (P t)) (X₀ + 1) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t ht
    exact ((mem_members _ _ _).mp ht).2 (h (P t) (p_positive t))
  simp [count, hempty]

theorem conditional_equivalence (external : PredecessorDensity) :
    Collatz ↔ ProgressionDensityOne :=
  ⟨collatz_implies_progression_density_one, conditional_collatz external⟩

theorem conditional_ordinary_collatz
    (external : PredecessorDensity) (project : ProgressionDensityOne) : OrdinaryCollatz :=
  collatz_iff_ordinary.mp (conditional_collatz external project)

theorem conditional_ordinary_equivalence (external : PredecessorDensity) :
    OrdinaryCollatz ↔ ProgressionDensityOne :=
  collatz_iff_ordinary.symm.trans (conditional_equivalence external)

end CollatzDensity
