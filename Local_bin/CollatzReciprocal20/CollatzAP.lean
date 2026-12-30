import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace CollatzAP

/-- The shortcut Collatz map, including its harmless value at zero. -/
def H (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- A concrete finite number of shortcut steps. -/
def orbit : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => H (orbit k n)

@[simp] theorem orbit_zero (n : Nat) : orbit 0 n = n := rfl
@[simp] theorem orbit_succ (k n : Nat) : orbit (k + 1) n = H (orbit k n) := rfl

theorem orbit_add (a b n : Nat) : orbit (a + b) n = orbit a (orbit b n) := by
  induction a with
  | zero => simp
  | succ a ih => simpa [Nat.succ_add] using congrArg H ih

theorem orbit_succ_first (k n : Nat) : orbit (k + 1) n = orbit k (H n) := by
  simpa using orbit_add k 1 n

/-- Forward orbits meet; no assumption of termination is built in. -/
def Meets (x y : Nat) : Prop := ∃ p q : Nat, orbit p x = orbit q y

theorem meets_refl (n : Nat) : Meets n n := ⟨0, 0, rfl⟩
theorem meets_symm {x y : Nat} (h : Meets x y) : Meets y x := by
  obtain ⟨p, q, hpq⟩ := h
  exact ⟨q, p, hpq.symm⟩

theorem meets_trans {x y z : Nat} (hxy : Meets x y) (hyz : Meets y z) :
    Meets x z := by
  obtain ⟨p, q, hpq⟩ := hxy
  obtain ⟨r, s, hrs⟩ := hyz
  refine ⟨r + p, q + s, ?_⟩
  rw [orbit_add, hpq, ← orbit_add, Nat.add_comm r q, orbit_add, hrs, ← orbit_add]

theorem meets_equivalence : Equivalence Meets :=
  ⟨meets_refl, @meets_symm, @meets_trans⟩

theorem meets_orbit (k n : Nat) : Meets n (orbit k n) := ⟨k, 0, rfl⟩

def Terminates (n : Nat) : Prop := ∃ k : Nat, orbit k n = 1
def Collatz : Prop := ∀ n : Nat, 0 < n → Terminates n

theorem orbit_one_cycle (k : Nat) : orbit k 1 = 1 ∨ orbit k 1 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rcases ih with h | h
    · exact Or.inr (by rw [orbit_succ, h]; decide)
    · exact Or.inl (by rw [orbit_succ, h]; decide)

theorem terminates_iff_meets_one (n : Nat) : Terminates n ↔ Meets n 1 := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, 0, hk⟩
  · rintro ⟨p, q, hpq⟩
    rcases orbit_one_cycle q with h | h
    · exact ⟨p, hpq.trans h⟩
    · refine ⟨p + 1, ?_⟩
      rw [orbit_succ, hpq, h]
      decide

theorem terminates_of_meets {x y : Nat} (hxy : Meets x y) (hy : Terminates y) :
    Terminates x :=
  (terminates_iff_meets_one x).mpr
    (meets_trans hxy ((terminates_iff_meets_one y).mp hy))

def Q (t : Nat) : Nat := 6144 * t + 6139

theorem q_positive (t : Nat) : 0 < Q t := by unfold Q; omega
theorem q_common_difference (t : Nat) : Q (t + 1) = Q t + 6144 := by
  unfold Q
  omega

theorem h_double (n : Nat) : H (2 * n) = n := by
  have he : (2 * n) % 2 = 0 := by omega
  rw [H, if_pos he]
  omega

theorem h_double_add_one (n : Nat) : H (2 * n + 1) = 3 * n + 2 := by
  have ho : (2 * n + 1) % 2 ≠ 0 := by omega
  rw [H, if_neg ho]
  omega

theorem q_eleven_steps (t : Nat) : orbit 11 (Q t) = 19683 * t + 19673 := by
  have h1 : H (6144 * t + 6139) = 9216 * t + 9209 := by unfold H; split <;> omega
  have h2 : H (9216 * t + 9209) = 13824 * t + 13814 := by unfold H; split <;> omega
  have h3 : H (13824 * t + 13814) = 6912 * t + 6907 := by unfold H; split <;> omega
  have h4 : H (6912 * t + 6907) = 10368 * t + 10361 := by unfold H; split <;> omega
  have h5 : H (10368 * t + 10361) = 15552 * t + 15542 := by unfold H; split <;> omega
  have h6 : H (15552 * t + 15542) = 7776 * t + 7771 := by unfold H; split <;> omega
  have h7 : H (7776 * t + 7771) = 11664 * t + 11657 := by unfold H; split <;> omega
  have h8 : H (11664 * t + 11657) = 17496 * t + 17486 := by unfold H; split <;> omega
  have h9 : H (17496 * t + 17486) = 8748 * t + 8743 := by unfold H; split <;> omega
  have h10 : H (8748 * t + 8743) = 13122 * t + 13115 := by unfold H; split <;> omega
  have h11 : H (13122 * t + 13115) = 19683 * t + 19673 := by unfold H; split <;> omega
  simp only [orbit, Q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

theorem q_nine_steps (t : Nat) : orbit 9 (Q t) = 8748 * t + 8743 := by
  have h1 : H (6144 * t + 6139) = 9216 * t + 9209 := by unfold H; split <;> omega
  have h2 : H (9216 * t + 9209) = 13824 * t + 13814 := by unfold H; split <;> omega
  have h3 : H (13824 * t + 13814) = 6912 * t + 6907 := by unfold H; split <;> omega
  have h4 : H (6912 * t + 6907) = 10368 * t + 10361 := by unfold H; split <;> omega
  have h5 : H (10368 * t + 10361) = 15552 * t + 15542 := by unfold H; split <;> omega
  have h6 : H (15552 * t + 15542) = 7776 * t + 7771 := by unfold H; split <;> omega
  have h7 : H (7776 * t + 7771) = 11664 * t + 11657 := by unfold H; split <;> omega
  have h8 : H (11664 * t + 11657) = 17496 * t + 17486 := by unfold H; split <;> omega
  have h9 : H (17496 * t + 17486) = 8748 * t + 8743 := by unfold H; split <;> omega
  simp only [orbit, Q, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Iteration of the unconditional odd-input pivot n -> 4n+1. -/
def pivot : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => 4 * pivot k n + 1

theorem pivot_ge (k n : Nat) : n ≤ pivot k n := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => simp only [pivot]; omega

theorem pivot_odd (k n : Nat) (hn : n % 2 = 1) : pivot k n % 2 = 1 := by
  cases k with
  | zero => exact hn
  | succ k => simp only [pivot]; omega

theorem pivot_step_meets (n : Nat) (hn : n % 2 = 1) : Meets n (4 * n + 1) := by
  have h1 : H (4 * n + 1) = 6 * n + 2 := by unfold H; split <;> omega
  have h2 : H (6 * n + 2) = 3 * n + 1 := by unfold H; split <;> omega
  have h3 : H (3 * n + 1) = H n := by unfold H; split <;> split <;> omega
  exact ⟨1, 3, by simp only [orbit, h1, h2, h3]⟩

theorem pivot_meets (k n : Nat) (hn : n % 2 = 1) : Meets n (pivot k n) := by
  induction k with
  | zero => exact meets_refl _
  | succ k ih => exact meets_trans ih (pivot_step_meets _ (pivot_odd k n hn))

theorem pivot_affine (k n : Nat) : pivot k n = 4 ^ k * n + pivot k 0 := by
  induction k with
  | zero => simp [pivot]
  | succ k ih =>
    simp only [pivot, Nat.pow_succ]
    rw [ih]
    grind

theorem pivot_center (k n : Nat) : 3 * pivot k n + 1 = 4 ^ k * (3 * n + 1) := by
  induction k with
  | zero => simp [pivot]
  | succ k ih =>
    calc
      3 * pivot (k + 1) n + 1 = 4 * (3 * pivot k n + 1) := by simp only [pivot]; omega
      _ = 4 * (4 ^ k * (3 * n + 1)) := by rw [ih]
      _ = 4 ^ (k + 1) * (3 * n + 1) := by simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]

theorem pivot_offset (k : Nat) : pivot k 0 = (4 ^ k - 1) / 3 := by
  have h := pivot_center k 0
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] at h
  omega

theorem pivot_mod (k m n : Nat) :
    pivot k n % m = ((4 ^ k % m) * (n % m) + ((4 ^ k - 1) / 3) % m) % m := by
  rw [pivot_affine, pivot_offset]
  simp [Nat.add_mod, Nat.mul_mod]

theorem pivot_jump (k m : Nat)
    (hc : 4 ^ k % m = 1) (hd : ((4 ^ k - 1) / 3) % m = k) (n : Nat) :
    pivot k n % m = (n + k) % m := by
  rw [pivot_mod, hc, hd]
  simp [Nat.add_mod]

/-- One ternary lifting step. Its two finite arithmetic certificates are explicit. -/
theorem lift_residue (m a n : Nat) (hn : n % 2 = 1)
    (hr : n % m = a % m)
    (hj : ∀ x : Nat, pivot m x % (3 * m) = (x + m) % (3 * m))
    (hc : ∀ x : Nat, x % m = a % m →
      x % (3 * m) = a % (3 * m) ∨
      (x + m) % (3 * m) = a % (3 * m) ∨
      (x + 2 * m) % (3 * m) = a % (3 * m)) :
    ∃ y : Nat, Meets n y ∧ y % 2 = 1 ∧ y % (3 * m) = a % (3 * m) := by
  rcases hc n hr with h0 | h1 | h2
  · exact ⟨n, meets_refl n, hn, h0⟩
  · exact ⟨pivot m n, pivot_meets m n hn, pivot_odd m n hn, (hj n).trans h1⟩
  · refine ⟨pivot m (pivot m n),
      meets_trans (pivot_meets m n hn) (pivot_meets m _ (pivot_odd m n hn)),
      pivot_odd m _ (pivot_odd m n hn), ?_⟩
    calc
      pivot m (pivot m n) % (3 * m) = (pivot m n + m) % (3 * m) := hj _
      _ = (pivot m n % (3 * m) + m) % (3 * m) := (Nat.mod_add_mod _ _ _).symm
      _ = ((n + m) % (3 * m) + m) % (3 * m) := by rw [hj]
      _ = (n + m + m) % (3 * m) := Nat.mod_add_mod _ _ _
      _ = (n + 2 * m) % (3 * m) := by congr 1; omega
      _ = a % (3 * m) := h2

private theorem cover1 (x : Nat) (hx : x % 1 = 19673 % 1) :
    x % 3 = 19673 % 3 ∨ (x + 1) % 3 = 19673 % 3 ∨ (x + 2 * 1) % 3 = 19673 % 3 := by omega
private theorem cover3 (x : Nat) (hx : x % 3 = 19673 % 3) :
    x % 9 = 19673 % 9 ∨ (x + 3) % 9 = 19673 % 9 ∨ (x + 2 * 3) % 9 = 19673 % 9 := by omega
private theorem cover9 (x : Nat) (hx : x % 9 = 19673 % 9) :
    x % 27 = 19673 % 27 ∨ (x + 9) % 27 = 19673 % 27 ∨ (x + 2 * 9) % 27 = 19673 % 27 := by omega
private theorem cover27 (x : Nat) (hx : x % 27 = 19673 % 27) :
    x % 81 = 19673 % 81 ∨ (x + 27) % 81 = 19673 % 81 ∨ (x + 2 * 27) % 81 = 19673 % 81 := by omega
private theorem cover81 (x : Nat) (hx : x % 81 = 19673 % 81) :
    x % 243 = 19673 % 243 ∨ (x + 81) % 243 = 19673 % 243 ∨ (x + 2 * 81) % 243 = 19673 % 243 := by omega
private theorem cover243 (x : Nat) (hx : x % 243 = 19673 % 243) :
    x % 729 = 19673 % 729 ∨ (x + 243) % 729 = 19673 % 729 ∨ (x + 2 * 243) % 729 = 19673 % 729 := by omega
private theorem cover729 (x : Nat) (hx : x % 729 = 19673 % 729) :
    x % 2187 = 19673 % 2187 ∨ (x + 729) % 2187 = 19673 % 2187 ∨ (x + 2 * 729) % 2187 = 19673 % 2187 := by omega
private theorem cover2187 (x : Nat) (hx : x % 2187 = 19673 % 2187) :
    x % 6561 = 19673 % 6561 ∨ (x + 2187) % 6561 = 19673 % 6561 ∨ (x + 2 * 2187) % 6561 = 19673 % 6561 := by omega
private theorem cover6561 (x : Nat) (hx : x % 6561 = 19673 % 6561) :
    x % 19683 = 19673 % 19683 ∨ (x + 6561) % 19683 = 19673 % 19683 ∨ (x + 2 * 6561) % 19683 = 19673 % 19683 := by omega

/-- All odd inputs have an equivalent representative in the required image residue. -/
theorem odd_meets_image_residue (n : Nat) (hn : n % 2 = 1) :
    ∃ y : Nat, Meets n y ∧ y % 19683 = 19673 := by
  have j0 := pivot_jump 1 3 (by decide +kernel) (by decide +kernel)
  have j1 := pivot_jump 3 9 (by decide +kernel) (by decide +kernel)
  have j2 := pivot_jump 9 27 (by decide +kernel) (by decide +kernel)
  have j3 := pivot_jump 27 81 (by decide +kernel) (by decide +kernel)
  have j4 := pivot_jump 81 243 (by decide +kernel) (by decide +kernel)
  have j5 := pivot_jump 243 729 (by decide +kernel) (by decide +kernel)
  have j6 := pivot_jump 729 2187 (by decide +kernel) (by decide +kernel)
  have j7 := pivot_jump 2187 6561 (by decide +kernel) (by decide +kernel)
  have j8 := pivot_jump 6561 19683 (by decide +kernel) (by decide +kernel)
  obtain ⟨n1, e1, o1, r1⟩ := lift_residue 1 19673 n hn
    ((Nat.mod_one n).trans (Nat.mod_one 19673).symm) j0 cover1
  obtain ⟨n2, e2, o2, r2⟩ := lift_residue 3 19673 n1 o1 r1 j1 cover3
  obtain ⟨n3, e3, o3, r3⟩ := lift_residue 9 19673 n2 o2 r2 j2 cover9
  obtain ⟨n4, e4, o4, r4⟩ := lift_residue 27 19673 n3 o3 r3 j3 cover27
  obtain ⟨n5, e5, o5, r5⟩ := lift_residue 81 19673 n4 o4 r4 j4 cover81
  obtain ⟨n6, e6, o6, r6⟩ := lift_residue 243 19673 n5 o5 r5 j5 cover243
  obtain ⟨n7, e7, o7, r7⟩ := lift_residue 729 19673 n6 o6 r6 j6 cover729
  obtain ⟨n8, e8, o8, r8⟩ := lift_residue 2187 19673 n7 o7 r7 j7 cover2187
  obtain ⟨n9, e9, _o9, r9⟩ := lift_residue 6561 19673 n8 o8 r8 j8 cover6561
  exact ⟨n9,
    meets_trans e1 (meets_trans e2 (meets_trans e3 (meets_trans e4
      (meets_trans e5 (meets_trans e6 (meets_trans e7 (meets_trans e8 e9))))))),
    r9⟩

theorem odd_meets_progression (n : Nat) (hn : n % 2 = 1) :
    ∃ t : Nat, Meets n (Q t) := by
  obtain ⟨y, hny, hy⟩ := odd_meets_image_residue n hn
  have he : orbit 11 (Q (y / 19683)) = y := by
    rw [q_eleven_steps]
    omega
  exact ⟨y / 19683, meets_trans hny (meets_symm ⟨11, 0, he⟩)⟩

/-- Specialized arithmetic-progression sufficiency, proved without importing Monks. -/
theorem progression_sufficient (n : Nat) (hn : 0 < n) :
    ∃ t : Nat, Meets n (Q t) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n % 2 = 0
    · have hpos : 0 < n / 2 := by omega
      have hlt : n / 2 < n := by omega
      obtain ⟨t, ht⟩ := ih (n / 2) hlt hpos
      have hh : H n = n / 2 := by simp [H, he]
      exact ⟨t, meets_trans ⟨1, 0, hh⟩ ht⟩
    · exact odd_meets_progression n (by omega)

theorem q_anchor : orbit 81 (Q 0) = 1 := by decide +kernel

theorem q_anchor_terminates : Terminates (Q 0) := ⟨81, q_anchor⟩

/-- This is the open universal progression claim, expressed as a proposition. -/
def AnchoredProgression : Prop := ∀ t : Nat, Meets (Q t) (Q 0)

def NeighborIdentity : Prop := ∀ t : Nat, Meets (Q (t + 1)) (Q t)

def EarlierRepresentative : Prop :=
  ∀ t : Nat, 0 < t → ∃ s : Nat, s < t ∧ Meets (Q t) (Q s)

theorem anchored_of_neighbors (h : NeighborIdentity) : AnchoredProgression := by
  intro t
  induction t with
  | zero => exact meets_refl _
  | succ t ih => exact meets_trans (h t) ih

theorem anchored_of_earlier (h : EarlierRepresentative) : AnchoredProgression := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hz : t = 0
    · subst t
      exact meets_refl _
    · obtain ⟨s, hst, hmeet⟩ := h t (by omega)
      exact meets_trans hmeet (ih s hst)

theorem neighbors_of_anchored (h : AnchoredProgression) : NeighborIdentity := by
  intro t
  exact meets_trans (h (t + 1)) (meets_symm (h t))

theorem earlier_of_anchored (h : AnchoredProgression) : EarlierRepresentative := by
  intro t ht
  exact ⟨0, ht, h t⟩

theorem progression_termination_iff_anchored :
    (∀ t : Nat, Terminates (Q t)) ↔ AnchoredProgression := by
  constructor
  · intro h t
    exact meets_trans ((terminates_iff_meets_one _).mp (h t))
      (meets_symm ((terminates_iff_meets_one _).mp q_anchor_terminates))
  · intro h t
    exact terminates_of_meets (h t) q_anchor_terminates

/-- Conditional closure with exactly one open arithmetic-progression hypothesis. -/
theorem collatz_of_anchored_progression (h : AnchoredProgression) : Collatz := by
  intro n hn
  obtain ⟨t, ht⟩ := progression_sufficient n hn
  exact terminates_of_meets (meets_trans ht (h t)) q_anchor_terminates

theorem collatz_iff_anchored_progression : Collatz ↔ AnchoredProgression := by
  constructor
  · intro h
    exact progression_termination_iff_anchored.mp (fun t => h (Q t) (q_positive t))
  · exact collatz_of_anchored_progression

theorem collatz_iff_neighbor_identity : Collatz ↔ NeighborIdentity := by
  constructor
  · intro h
    exact neighbors_of_anchored (collatz_iff_anchored_progression.mp h)
  · intro h
    exact collatz_of_anchored_progression (anchored_of_neighbors h)

theorem collatz_iff_earlier_representative : Collatz ↔ EarlierRepresentative := by
  constructor
  · intro h
    exact earlier_of_anchored (collatz_iff_anchored_progression.mp h)
  · intro h
    exact collatz_of_anchored_progression (anchored_of_earlier h)

/-- The common endpoint of the original thirty-step pair. -/
def E (v : Nat) : Nat := 531441 * v + 487829

theorem merge30_left (v : Nat) :
    orbit 30 (3221225472 * v + 2956873723) = E v := by
  have h1 : H (3221225472 * v + 2956873723) = 4831838208 * v + 4435310585 := by unfold H; split <;> omega
  have h2 : H (4831838208 * v + 4435310585) = 7247757312 * v + 6652965878 := by unfold H; split <;> omega
  have h3 : H (7247757312 * v + 6652965878) = 3623878656 * v + 3326482939 := by unfold H; split <;> omega
  have h4 : H (3623878656 * v + 3326482939) = 5435817984 * v + 4989724409 := by unfold H; split <;> omega
  have h5 : H (5435817984 * v + 4989724409) = 8153726976 * v + 7484586614 := by unfold H; split <;> omega
  have h6 : H (8153726976 * v + 7484586614) = 4076863488 * v + 3742293307 := by unfold H; split <;> omega
  have h7 : H (4076863488 * v + 3742293307) = 6115295232 * v + 5613439961 := by unfold H; split <;> omega
  have h8 : H (6115295232 * v + 5613439961) = 9172942848 * v + 8420159942 := by unfold H; split <;> omega
  have h9 : H (9172942848 * v + 8420159942) = 4586471424 * v + 4210079971 := by unfold H; split <;> omega
  have h10 : H (4586471424 * v + 4210079971) = 6879707136 * v + 6315119957 := by unfold H; split <;> omega
  have h11 : H (6879707136 * v + 6315119957) = 10319560704 * v + 9472679936 := by unfold H; split <;> omega
  have h12 : H (10319560704 * v + 9472679936) = 5159780352 * v + 4736339968 := by unfold H; split <;> omega
  have h13 : H (5159780352 * v + 4736339968) = 2579890176 * v + 2368169984 := by unfold H; split <;> omega
  have h14 : H (2579890176 * v + 2368169984) = 1289945088 * v + 1184084992 := by unfold H; split <;> omega
  have h15 : H (1289945088 * v + 1184084992) = 644972544 * v + 592042496 := by unfold H; split <;> omega
  have h16 : H (644972544 * v + 592042496) = 322486272 * v + 296021248 := by unfold H; split <;> omega
  have h17 : H (322486272 * v + 296021248) = 161243136 * v + 148010624 := by unfold H; split <;> omega
  have h18 : H (161243136 * v + 148010624) = 80621568 * v + 74005312 := by unfold H; split <;> omega
  have h19 : H (80621568 * v + 74005312) = 40310784 * v + 37002656 := by unfold H; split <;> omega
  have h20 : H (40310784 * v + 37002656) = 20155392 * v + 18501328 := by unfold H; split <;> omega
  have h21 : H (20155392 * v + 18501328) = 10077696 * v + 9250664 := by unfold H; split <;> omega
  have h22 : H (10077696 * v + 9250664) = 5038848 * v + 4625332 := by unfold H; split <;> omega
  have h23 : H (5038848 * v + 4625332) = 2519424 * v + 2312666 := by unfold H; split <;> omega
  have h24 : H (2519424 * v + 2312666) = 1259712 * v + 1156333 := by unfold H; split <;> omega
  have h25 : H (1259712 * v + 1156333) = 1889568 * v + 1734500 := by unfold H; split <;> omega
  have h26 : H (1889568 * v + 1734500) = 944784 * v + 867250 := by unfold H; split <;> omega
  have h27 : H (944784 * v + 867250) = 472392 * v + 433625 := by unfold H; split <;> omega
  have h28 : H (472392 * v + 433625) = 708588 * v + 650438 := by unfold H; split <;> omega
  have h29 : H (708588 * v + 650438) = 354294 * v + 325219 := by unfold H; split <;> omega
  have h30 : H (354294 * v + 325219) = 531441 * v + 487829 := by unfold H; split <;> omega
  simp only [orbit, E, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30]

theorem merge30_right (v : Nat) :
    orbit 30 (3221225472 * v + 2956879867) = E v := by
  have h1 : H (3221225472 * v + 2956879867) = 4831838208 * v + 4435319801 := by unfold H; split <;> omega
  have h2 : H (4831838208 * v + 4435319801) = 7247757312 * v + 6652979702 := by unfold H; split <;> omega
  have h3 : H (7247757312 * v + 6652979702) = 3623878656 * v + 3326489851 := by unfold H; split <;> omega
  have h4 : H (3623878656 * v + 3326489851) = 5435817984 * v + 4989734777 := by unfold H; split <;> omega
  have h5 : H (5435817984 * v + 4989734777) = 8153726976 * v + 7484602166 := by unfold H; split <;> omega
  have h6 : H (8153726976 * v + 7484602166) = 4076863488 * v + 3742301083 := by unfold H; split <;> omega
  have h7 : H (4076863488 * v + 3742301083) = 6115295232 * v + 5613451625 := by unfold H; split <;> omega
  have h8 : H (6115295232 * v + 5613451625) = 9172942848 * v + 8420177438 := by unfold H; split <;> omega
  have h9 : H (9172942848 * v + 8420177438) = 4586471424 * v + 4210088719 := by unfold H; split <;> omega
  have h10 : H (4586471424 * v + 4210088719) = 6879707136 * v + 6315133079 := by unfold H; split <;> omega
  have h11 : H (6879707136 * v + 6315133079) = 10319560704 * v + 9472699619 := by unfold H; split <;> omega
  have h12 : H (10319560704 * v + 9472699619) = 15479341056 * v + 14209049429 := by unfold H; split <;> omega
  have h13 : H (15479341056 * v + 14209049429) = 23219011584 * v + 21313574144 := by unfold H; split <;> omega
  have h14 : H (23219011584 * v + 21313574144) = 11609505792 * v + 10656787072 := by unfold H; split <;> omega
  have h15 : H (11609505792 * v + 10656787072) = 5804752896 * v + 5328393536 := by unfold H; split <;> omega
  have h16 : H (5804752896 * v + 5328393536) = 2902376448 * v + 2664196768 := by unfold H; split <;> omega
  have h17 : H (2902376448 * v + 2664196768) = 1451188224 * v + 1332098384 := by unfold H; split <;> omega
  have h18 : H (1451188224 * v + 1332098384) = 725594112 * v + 666049192 := by unfold H; split <;> omega
  have h19 : H (725594112 * v + 666049192) = 362797056 * v + 333024596 := by unfold H; split <;> omega
  have h20 : H (362797056 * v + 333024596) = 181398528 * v + 166512298 := by unfold H; split <;> omega
  have h21 : H (181398528 * v + 166512298) = 90699264 * v + 83256149 := by unfold H; split <;> omega
  have h22 : H (90699264 * v + 83256149) = 136048896 * v + 124884224 := by unfold H; split <;> omega
  have h23 : H (136048896 * v + 124884224) = 68024448 * v + 62442112 := by unfold H; split <;> omega
  have h24 : H (68024448 * v + 62442112) = 34012224 * v + 31221056 := by unfold H; split <;> omega
  have h25 : H (34012224 * v + 31221056) = 17006112 * v + 15610528 := by unfold H; split <;> omega
  have h26 : H (17006112 * v + 15610528) = 8503056 * v + 7805264 := by unfold H; split <;> omega
  have h27 : H (8503056 * v + 7805264) = 4251528 * v + 3902632 := by unfold H; split <;> omega
  have h28 : H (4251528 * v + 3902632) = 2125764 * v + 1951316 := by unfold H; split <;> omega
  have h29 : H (2125764 * v + 1951316) = 1062882 * v + 975658 := by unfold H; split <;> omega
  have h30 : H (1062882 * v + 975658) = 531441 * v + 487829 := by unfold H; split <;> omega
  simp only [orbit, E, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30]

theorem merge30_pair (v : Nat) :
    orbit 30 (3221225472 * v + 2956873723) = E v ∧
    orbit 30 (3221225472 * v + 2956879867) = E v :=
  ⟨merge30_left v, merge30_right v⟩

/-- Actual adjacent progression terms, on the stated infinite residue family. -/
theorem q_neighbor_orbit_identity (v : Nat) :
    orbit 30 (Q (524288 * v + 481261)) = orbit 30 (Q (524288 * v + 481262)) := by
  have hl : Q (524288 * v + 481261) = 3221225472 * v + 2956873723 := by unfold Q; omega
  have hr : Q (524288 * v + 481262) = 3221225472 * v + 2956879867 := by unfold Q; omega
  rw [hl, hr, merge30_left, merge30_right]

theorem q_neighbor_residue_family (v : Nat) :
    Meets (Q (524288 * v + 481261)) (Q (524288 * v + 481262)) :=
  ⟨30, 30, q_neighbor_orbit_identity v⟩

theorem e_anchor : orbit 92 (E 0) = 1 := by decide +kernel

theorem first_neighbor_pair_terminates :
    Terminates (Q 481261) ∧ Terminates (Q 481262) := by
  exact ⟨⟨122, by decide +kernel⟩, ⟨122, by decide +kernel⟩⟩


theorem three_step_growing_block (v : Nat) : orbit 3 (16 * v + 11) = 18 * v + 13 := by
  have h1 : H (16 * v + 11) = 24 * v + 17 := by unfold H; split <;> omega
  have h2 : H (24 * v + 17) = 36 * v + 26 := by unfold H; split <;> omega
  have h3 : H (36 * v + 26) = 18 * v + 13 := by unfold H; split <;> omega
  simp only [orbit, h1, h2, h3]

/-- Thirteen actual growing blocks, with every intermediate shortcut value surviving. -/
def SurvivesBBlocks (n k : Nat) : Prop :=
  (∀ j : Fin k, orbit (3 * j.val) n % 16 = 11) ∧
  (∀ j : Fin (3 * k + 1), n ≤ orbit j.val n)

def counterexample13 : Nat := Q 536870911

theorem counterexample13_value : counterexample13 = 3298534883323 := by decide +kernel
theorem counterexample13_endpoint : orbit 39 counterexample13 = 15251194969969 := by decide +kernel
theorem counterexample13_survives : SurvivesBBlocks counterexample13 13 := by
  unfold SurvivesBBlocks
  decide +kernel

theorem universal_thirteen_block_exclusion_false :
    ¬ (∀ n : Nat, 0 < n → ¬ SurvivesBBlocks n 13) := by
  intro h
  exact h counterexample13 (by decide) counterexample13_survives

/-- An exact return between two subprogressions of Q. -/
theorem q_three_step_return (u : Nat) :
    orbit 3 (Q (8 * u + 7)) = Q (9 * u + 8) := by
  have h1 : H (49152 * u + 49147) = 73728 * u + 73721 := by
    unfold H; split <;> omega
  have h2 : H (73728 * u + 73721) = 110592 * u + 110582 := by
    unfold H; split <;> omega
  have h3 : H (110592 * u + 110582) = 55296 * u + 55291 := by
    unfold H; split <;> omega
  have hl : Q (8 * u + 7) = 49152 * u + 49147 := by unfold Q; omega
  have hr : Q (9 * u + 8) = 55296 * u + 55291 := by unfold Q; omega
  rw [hl, hr]
  simp only [orbit, h1, h2, h3]

theorem q_nine_to_eight (u : Nat) :
    Meets (Q (9 * u + 8)) (Q (8 * u + 7)) :=
  ⟨0, 3, (q_three_step_return u).symm⟩

theorem q_nine_to_eight_descent (u : Nat) :
    8 * u + 7 < 9 * u + 8 ∧
      Meets (Q (9 * u + 8)) (Q (8 * u + 7)) :=
  ⟨by omega, q_nine_to_eight u⟩

theorem q_centered_three_step (m : Nat) (hm : 0 < m) :
    orbit 3 (Q (8 * m - 1)) = Q (9 * m - 1) := by
  have hl : 8 * (m - 1) + 7 = 8 * m - 1 := by omega
  have hr : 9 * (m - 1) + 8 = 9 * m - 1 := by omega
  simpa only [hl, hr] using q_three_step_return (m - 1)

/-- Arbitrarily many returns, with an explicit orbit witness of length 3*k. -/
theorem q_iterated_return (k m : Nat) (hm : 0 < m) :
    orbit (3 * k) (Q (8 ^ k * m - 1)) = Q (9 ^ k * m - 1) := by
  induction k generalizing m with
  | zero => simp [orbit]
  | succ k ih =>
    have hpos : 0 < 8 ^ k * m := Nat.mul_pos (Nat.pow_pos (by decide)) hm
    have h8 : 8 ^ (k + 1) * m = 8 * (8 ^ k * m) := by
      simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]
    have h9 : 9 ^ k * (9 * m) = 9 ^ (k + 1) * m := by
      simp [Nat.pow_succ, Nat.mul_assoc]
    have hmixed : 9 * (8 ^ k * m) = 8 ^ k * (9 * m) := by
      simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    rw [Nat.mul_succ, orbit_add, h8, q_centered_three_step _ hpos, hmixed,
      ih (9 * m) (by omega), h9]

theorem q_iterated_meets (k m : Nat) (hm : 0 < m) :
    Meets (Q (9 ^ k * m - 1)) (Q (8 ^ k * m - 1)) :=
  ⟨0, 3 * k, (q_iterated_return k m hm).symm⟩

theorem q_iterated_descent (k m : Nat) (hk : 0 < k) (hm : 0 < m) :
    8 ^ k * m - 1 < 9 ^ k * m - 1 ∧
      Meets (Q (9 ^ k * m - 1)) (Q (8 ^ k * m - 1)) := by
  have hp : 8 ^ k < 9 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
  have hmul := Nat.mul_lt_mul_of_pos_right hp hm
  have hpos : 0 < 8 ^ k * m := Nat.mul_pos (Nat.pow_pos (by decide)) hm
  exact ⟨by omega, q_iterated_meets k m hm⟩

/-- Merge upward by one index, then use the three-step return backward. -/
theorem q_merge_then_strip_orbit (u : Nat) :
    orbit 30 (Q (4718592 * u + 3626989)) =
      orbit 33 (Q (4194304 * u + 3223991)) := by
  have hm : orbit 30 (Q (4718592 * u + 3626989)) =
      orbit 30 (Q (4718592 * u + 3626990)) := by
    have hl : 524288 * (9 * u + 6) + 481261 = 4718592 * u + 3626989 := by omega
    have hr : 524288 * (9 * u + 6) + 481262 = 4718592 * u + 3626990 := by omega
    simpa only [hl, hr] using q_neighbor_orbit_identity (9 * u + 6)
  have hd : orbit 3 (Q (4194304 * u + 3223991)) =
      Q (4718592 * u + 3626990) := by
    have hl : 9 * (524288 * u + 402998) + 8 = 4718592 * u + 3626990 := by
      clear hm
      omega
    have hr : 8 * (524288 * u + 402998) + 7 = 4194304 * u + 3223991 := by
      clear hm hl
      omega
    simpa only [hl, hr] using q_three_step_return (524288 * u + 402998)
  calc
    orbit 30 (Q (4718592 * u + 3626989)) =
        orbit 30 (Q (4718592 * u + 3626990)) := hm
    _ = orbit 30 (orbit 3 (Q (4194304 * u + 3223991))) := congrArg (orbit 30) hd.symm
    _ = orbit 33 (Q (4194304 * u + 3223991)) := (orbit_add 30 3 _).symm

theorem q_merge_then_strip (u : Nat) :
    Meets (Q (4718592 * u + 3626989)) (Q (4194304 * u + 3223991)) :=
  ⟨30, 33, q_merge_then_strip_orbit u⟩

theorem q_merge_then_strip_descent (u : Nat) :
    4194304 * u + 3223991 < 4718592 * u + 3626989 ∧
      Meets (Q (4718592 * u + 3626989)) (Q (4194304 * u + 3223991)) :=
  ⟨by omega, q_merge_then_strip u⟩

/-- Three explicit residue families with unconditional earlier representatives. -/
def KnownDescent (t : Nat) : Prop :=
  t % 9 = 8 ∨ t % 524288 = 481262 ∨ t % 4718592 = 3626989

theorem known_descent_earlier (t : Nat) (ht : KnownDescent t) :
    ∃ s : Nat, s < t ∧ Meets (Q t) (Q s) := by
  rcases ht with h9 | hmerge | hcombined
  · have he : t = 9 * (t / 9) + 8 := by omega
    refine ⟨8 * (t / 9) + 7, by omega, ?_⟩
    simpa only [← he] using q_nine_to_eight (t / 9)
  · have he : t = 524288 * (t / 524288) + 481262 := by omega
    refine ⟨524288 * (t / 524288) + 481261, by omega, ?_⟩
    simpa only [← he] using meets_symm (q_neighbor_residue_family (t / 524288))
  · have he : t = 4718592 * (t / 4718592) + 3626989 := by omega
    refine ⟨4194304 * (t / 4718592) + 3223991, by omega, ?_⟩
    simpa only [← he] using q_merge_then_strip (t / 4718592)

/-- Iterating the proved decreases always reaches an index outside their domains. -/
theorem progression_residual_representative (t : Nat) :
    ∃ s : Nat, s ≤ t ∧ ¬ KnownDescent s ∧ Meets (Q t) (Q s) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hk : KnownDescent t
    · obtain ⟨u, hut, htu⟩ := known_descent_earlier t hk
      obtain ⟨s, hsu, hs, hus⟩ := ih u hut
      exact ⟨s, Nat.le_trans hsu (Nat.le_of_lt hut), hs, meets_trans htu hus⟩
    · exact ⟨t, Nat.le_refl t, hk, meets_refl _⟩

/-- Only indices outside the proved descent families remain as hypotheses. -/
def ResidualEarlier : Prop :=
  ∀ t : Nat, 0 < t → ¬ KnownDescent t →
    ∃ s : Nat, s < t ∧ Meets (Q t) (Q s)

theorem earlier_iff_residual : EarlierRepresentative ↔ ResidualEarlier := by
  constructor
  · intro h t ht _
    exact h t ht
  · intro h t ht
    by_cases hk : KnownDescent t
    · exact known_descent_earlier t hk
    · exact h t ht hk

theorem collatz_iff_residual_earlier : Collatz ↔ ResidualEarlier :=
  collatz_iff_earlier_representative.trans earlier_iff_residual

/-- A least nonterminating Q-index cannot lie in a proved descent family. -/
theorem least_bad_index_restrictions (t : Nat)
    (hbad : ¬ Terminates (Q t))
    (hsmall : ∀ s : Nat, s < t → Terminates (Q s)) :
    0 < t ∧ t % 9 ≠ 8 ∧ t % 524288 ≠ 481262 ∧
      t % 4718592 ≠ 3626989 := by
  have hpos : 0 < t := by
    by_cases ht : t = 0
    · exact False.elim (hbad (by simpa only [ht] using q_anchor_terminates))
    · omega
  have hexcluded : ¬ KnownDescent t := by
    intro hk
    obtain ⟨s, hst, hmeet⟩ := known_descent_earlier t hk
    exact hbad (terminates_of_meets hmeet (hsmall s hst))
  exact ⟨hpos, fun h => hexcluded (Or.inl h),
    fun h => hexcluded (Or.inr (Or.inl h)), fun h => hexcluded (Or.inr (Or.inr h))⟩


/-- Number of odd branches in the first k shortcut steps from n. -/
def oddSteps : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => oddSteps k (H n) + if n % 2 = 0 then 0 else 1

theorem h_even_offset (u n : Nat) :
    H (2 * u + n) = (if n % 2 = 0 then 1 else 3) * u + H n := by
  by_cases he : n % 2 = 0
  · have hu : (2 * u + n) % 2 = 0 := by omega
    simp only [H, he, hu, ite_true, Nat.one_mul]
    omega
  · have hu : (2 * u + n) % 2 ≠ 0 := by omega
    simp only [H, he, hu, ite_false]
    omega

/-- A fixed finite parity prefix lifts to an exact identity for every u. -/
theorem orbit_affine_lift (k n u : Nat) :
    orbit k (2 ^ k * u + n) = 3 ^ oddSteps k n * u + orbit k n := by
  induction k generalizing n u with
  | zero => simp [orbit, oddSteps]
  | succ k ih =>
    have hin : 2 ^ (k + 1) * u + n = 2 * (2 ^ k * u) + n := by
      simp only [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]
    rw [orbit_succ_first, hin, h_even_offset]
    by_cases he : n % 2 = 0
    · simp only [he, ite_true, Nat.one_mul]
      rw [ih]
      simp only [oddSteps, he, ite_true, Nat.add_zero, orbit_succ_first]
    · simp only [he, ite_false]
      have hmul : 3 * (2 ^ k * u) = 2 ^ k * (3 * u) := by
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [hmul, ih]
      simp only [oddSteps, he, ite_false, orbit_succ_first, Nat.pow_succ, Nat.mul_assoc]

structure CPlusSeed where
  residue : Nat
  steps : Nat
  odds : Nat
deriving DecidableEq

/-- The frozen 34 residues and finite anchor certificates. -/
def cplusSeeds : List CPlusSeed := [
  ⟨27, 70, 41⟩,
  ⟨31, 67, 39⟩,
  ⟨63, 68, 39⟩,
  ⟨91, 59, 33⟩,
  ⟨103, 56, 31⟩,
  ⟨111, 45, 24⟩,
  ⟨127, 31, 15⟩,
  ⟨159, 36, 18⟩,
  ⟨231, 81, 46⟩,
  ⟨255, 32, 15⟩,
  ⟨283, 40, 20⟩,
  ⟨303, 29, 13⟩,
  ⟨319, 37, 18⟩,
  ⟨327, 91, 52⟩,
  ⟨367, 31, 14⟩,
  ⟨411, 85, 48⟩,
  ⟨415, 85, 48⟩,
  ⟨423, 23, 9⟩,
  ⟨447, 63, 34⟩,
  ⟨487, 90, 51⟩,
  ⟨495, 63, 34⟩,
  ⟨507, 25, 10⟩,
  ⟨511, 41, 20⟩,
  ⟨543, 87, 49⟩,
  ⟨559, 57, 30⟩,
  ⟨583, 22, 8⟩,
  ⟨603, 46, 23⟩,
  ⟨615, 46, 23⟩,
  ⟨639, 84, 47⟩,
  ⟨667, 92, 52⟩,
  ⟨679, 43, 21⟩,
  ⟨703, 108, 62⟩,
  ⟨751, 89, 50⟩,
  ⟨763, 97, 55⟩
]

theorem cplus_seed_certificates :
    ∀ r ∈ cplusSeeds,
      orbit r.steps r.residue = 1 ∧
      oddSteps r.steps r.residue = r.odds ∧
      8 ≤ r.steps ∧ r.odds ≤ 62 := by
  decide +kernel

def N (s t : Nat) : Nat := 768 * t + s

def CPlus (n : Nat) : Prop :=
  ∃ r ∈ cplusSeeds, ∃ t : Nat, n = N r.residue t

def cplusScale (r : CPlusSeed) : Nat :=
  2 ^ (r.steps - 8) * 3 ^ (62 - r.odds)

/-- One endpoint progression shared by a subprogression of every C+ family. -/
theorem cplus_common_endpoint (r : CPlusSeed) (hr : r ∈ cplusSeeds) (u : Nat) :
    orbit r.steps (N r.residue (cplusScale r * u)) = 3 ^ 63 * u + 1 := by
  obtain ⟨ha, ho, hh, hb⟩ := cplus_seed_certificates r hr
  have h2 : 2 ^ 8 * 2 ^ (r.steps - 8) = 2 ^ r.steps := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have h3 : 3 * 3 ^ (62 - r.odds) = 3 ^ (63 - r.odds) := by
    rw [← Nat.pow_succ']
    congr 1
    omega
  have hin : N r.residue (cplusScale r * u) =
      2 ^ r.steps * (3 ^ (63 - r.odds) * u) + r.residue := by
    unfold N cplusScale
    have he : (768 : Nat) = 2 ^ 8 * 3 := by decide
    rw [he]
    calc
      2 ^ 8 * 3 * (2 ^ (r.steps - 8) * 3 ^ (62 - r.odds) * u) + r.residue
        = (2 ^ 8 * 2 ^ (r.steps - 8)) * (3 * 3 ^ (62 - r.odds)) * u + r.residue := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = 2 ^ r.steps * (3 ^ (63 - r.odds) * u) + r.residue := by rw [h2, h3, Nat.mul_assoc]
  rw [hin, orbit_affine_lift, ha, ho, ← Nat.mul_assoc, ← Nat.pow_add]
  have he : r.odds + (63 - r.odds) = 63 := by omega
  rw [he]

theorem cplus_scaled_member (r : CPlusSeed) (hr : r ∈ cplusSeeds) (u : Nat) :
    CPlus (N r.residue (cplusScale r * u)) :=
  ⟨r, hr, cplusScale r * u, rfl⟩

theorem cplus_interfamily_meets (r s : CPlusSeed)
    (hr : r ∈ cplusSeeds) (hs : s ∈ cplusSeeds) (u : Nat) :
    Meets (N r.residue (cplusScale r * u)) (N s.residue (cplusScale s * u)) := by
  exact ⟨r.steps, s.steps,
    (cplus_common_endpoint r hr u).trans (cplus_common_endpoint s hs u).symm⟩

theorem cplus_scale_bounds :
    ∀ r ∈ cplusSeeds,
      1 < r.residue ∧ 3 ^ 63 < 768 * cplusScale r ∧ 1 < cplusScale r := by
  decide +kernel

theorem cplus_common_endpoint_smaller (r : CPlusSeed)
    (hr : r ∈ cplusSeeds) (u : Nat) :
    3 ^ 63 * u + 1 < N r.residue (cplusScale r * u) := by
  obtain ⟨hs, hc, _⟩ := cplus_scale_bounds r hr
  have hm := Nat.mul_le_mul_right u (Nat.le_of_lt hc)
  unfold N
  rw [← Nat.mul_assoc]
  omega

theorem cplus_subprogression_descent (r : CPlusSeed)
    (hr : r ∈ cplusSeeds) (u : Nat) :
    ∃ m : Nat, 0 < m ∧ m < N r.residue (cplusScale r * u) ∧
      Meets (N r.residue (cplusScale r * u)) m := by
  exact ⟨3 ^ 63 * u + 1, by omega,
    cplus_common_endpoint_smaller r hr u,
    ⟨r.steps, 0, cplus_common_endpoint r hr u⟩⟩

theorem cplus_positive {n : Nat} (hn : CPlus n) : 0 < n := by
  obtain ⟨r, hr, t, rfl⟩ := hn
  have hs := (cplus_scale_bounds r hr).1
  unfold N
  omega

theorem q_in_cplus (t : Nat) : CPlus (Q t) := by
  refine ⟨⟨763, 97, 55⟩, by decide +kernel, 8 * t + 7, ?_⟩
  unfold Q N
  dsimp
  omega

/-- C+ suffices by the independently proved Q representative theorem. -/
theorem collatz_iff_cplus_termination :
    Collatz ↔ ∀ n : Nat, CPlus n → Terminates n := by
  constructor
  · intro hc n hn
    exact hc n (cplus_positive hn)
  · intro hc n hn
    obtain ⟨t, ht⟩ := progression_sufficient n hn
    exact terminates_of_meets ht (hc (Q t) (q_in_cplus t))


theorem four_pow_three_power (k : Nat) :
    ∃ c : Nat, 4 ^ (3 ^ k) = 1 + 3 * 3 ^ k + 9 * 3 ^ k * c := by
  induction k with
  | zero => exact ⟨0, by decide⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + 3 ^ k * (1 + 3 * c) ^ 2 + (3 ^ k) ^ 2 * (1 + 3 * c) ^ 3, ?_⟩
    rw [Nat.pow_succ 3 k, Nat.pow_mul, hc]
    simp only [Nat.pow_succ, Nat.pow_zero]
    grind

theorem pivot_ternary_jump (k n : Nat) :
    pivot (3 ^ k) n % (3 * 3 ^ k) = (n + 3 ^ k) % (3 * 3 ^ k) := by
  obtain ⟨c, hc⟩ := four_pow_three_power k
  have hp := pivot_center (3 ^ k) n
  rw [hc] at hp
  have he : pivot (3 ^ k) n =
      n + 3 ^ k + (3 * 3 ^ k) * (n + c + 3 * c * n) := by grind
  rw [he, Nat.add_mul_mod_self_left]

theorem ternary_residue_cover (m a x : Nat) (hm : 0 < m)
    (hx : x % m = a % m) :
    x % (3 * m) = a % (3 * m) ∨
    (x + m) % (3 * m) = a % (3 * m) ∨
    (x + 2 * m) % (3 * m) = a % (3 * m) := by
  have hd : x / m % 3 = a / m % 3 ∨
      (x / m + 1) % 3 = a / m % 3 ∨
      (x / m + 2) % 3 = a / m % 3 := by omega
  have hr (j : Nat) : (x + j * m) % (3 * m) =
      x % m + m * ((x / m + j) % 3) := by
    rw [Nat.mul_comm 3 m, Nat.mod_mul]
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hm]
  have ha : a % (3 * m) = a % m + m * (a / m % 3) := by
    rw [Nat.mul_comm 3 m, Nat.mod_mul]
  rcases hd with h0 | h1 | h2
  · left
    have h := hr 0
    simpa [ha, hx, h0] using h
  · right; left
    have h := hr 1
    simpa [ha, hx, h1] using h
  · right; right
    rw [hr, ha, hx, h2]

theorem odd_meets_ternary_residue (k a n : Nat) (hn : n % 2 = 1) :
    ∃ y : Nat, Meets n y ∧ y % 2 = 1 ∧ y % (3 ^ k) = a % (3 ^ k) := by
  induction k with
  | zero => exact ⟨n, meets_refl n, hn, by simp [Nat.mod_one]⟩
  | succ k ih =>
    obtain ⟨x, hnx, hx, hr⟩ := ih
    obtain ⟨y, hxy, hy, hs⟩ := lift_residue (3 ^ k) a x hx hr
      (pivot_ternary_jump k)
      (fun z hz => ternary_residue_cover (3 ^ k) a z (Nat.pow_pos (by decide)) hz)
    refine ⟨y, meets_trans hnx hxy, hy, ?_⟩
    simpa only [Nat.pow_succ', Nat.succ_eq_add_one] using hs

def Z (u : Nat) : Nat := 3 ^ 63 * u + 1

/-- Every positive input has an equivalent representative in the common endpoint progression. -/
theorem endpoint_progression_sufficient (n : Nat) (hn : 0 < n) :
    ∃ u : Nat, Meets n (Z u) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n % 2 = 0
    · have hpos : 0 < n / 2 := by omega
      have hlt : n / 2 < n := by omega
      obtain ⟨u, hu⟩ := ih (n / 2) hlt hpos
      have hh : H n = n / 2 := by simp [H, he]
      exact ⟨u, meets_trans ⟨1, 0, hh⟩ hu⟩
    · obtain ⟨y, hny, _hy, hr⟩ := odd_meets_ternary_residue 63 1 n (by omega)
      have hm : 1 % (3 ^ 63) = 1 := by decide +kernel
      rw [hm] at hr
      have heq : Z (y / 3 ^ 63) = y := by
        unfold Z
        rw [Nat.add_comm, ← hr]
        exact Nat.mod_add_div y (3 ^ 63)
      refine ⟨y / 3 ^ 63, ?_⟩
      rw [heq]
      exact hny

theorem cplus_meets_endpoint (r : CPlusSeed) (hr : r ∈ cplusSeeds) (u : Nat) :
    Meets (N r.residue (cplusScale r * u)) (Z u) :=
  ⟨r.steps, 0, cplus_common_endpoint r hr u⟩

theorem cplus_group_connection_iff (r s : CPlusSeed)
    (hr : r ∈ cplusSeeds) (hs : s ∈ cplusSeeds) (u v : Nat) :
    Meets (N r.residue (cplusScale r * u)) (N s.residue (cplusScale s * v)) ↔
      Meets (Z u) (Z v) := by
  constructor
  · intro h
    exact meets_trans (meets_symm (cplus_meets_endpoint r hr u))
      (meets_trans h (cplus_meets_endpoint s hs v))
  · intro h
    exact meets_trans (cplus_meets_endpoint r hr u)
      (meets_trans h (meets_symm (cplus_meets_endpoint s hs v)))

theorem cplus_group_anchor_iff (r : CPlusSeed) (hr : r ∈ cplusSeeds) (u : Nat) :
    Meets (N r.residue (cplusScale r * u)) 1 ↔ Meets (Z u) 1 := by
  constructor
  · intro h
    exact meets_trans (meets_symm (cplus_meets_endpoint r hr u)) h
  · intro h
    exact meets_trans (cplus_meets_endpoint r hr u) h

def EndpointAnchored : Prop := ∀ u : Nat, Meets (Z u) 1

theorem collatz_iff_endpoint_anchored : Collatz ↔ EndpointAnchored := by
  constructor
  · intro h u
    exact (terminates_iff_meets_one _).mp (h (Z u) (by unfold Z; omega))
  · intro h n hn
    obtain ⟨u, hu⟩ := endpoint_progression_sufficient n hn
    exact (terminates_iff_meets_one _).mpr (meets_trans hu (h u))

theorem collatz_iff_one_cplus_family_anchored (r : CPlusSeed) (hr : r ∈ cplusSeeds) :
    Collatz ↔ ∀ u : Nat, Meets (N r.residue (cplusScale r * u)) 1 := by
  rw [collatz_iff_endpoint_anchored]
  exact ⟨fun h u => (cplus_group_anchor_iff r hr u).mpr (h u),
    fun h u => (cplus_group_anchor_iff r hr u).mp (h u)⟩

theorem collatz_iff_all_cplus_groups_anchored :
    Collatz ↔ ∀ r ∈ cplusSeeds, ∀ u : Nat, Meets (N r.residue (cplusScale r * u)) 1 := by
  constructor
  · intro h r hr
    exact (collatz_iff_one_cplus_family_anchored r hr).mp h
  · intro h
    have hr : (⟨27, 70, 41⟩ : CPlusSeed) ∈ cplusSeeds := by decide +kernel
    exact (collatz_iff_one_cplus_family_anchored _ hr).mpr (h _ hr)

theorem endpoint_four_to_three (u : Nat) : orbit 2 (Z (4 * u)) = Z (3 * u) := by
  have h1 : H (3 ^ 63 * (4 * u) + 1) = 6 * 3 ^ 63 * u + 2 := by
    unfold H
    split <;> omega
  have h2 : H (6 * 3 ^ 63 * u + 2) = 3 ^ 63 * (3 * u) + 1 := by
    unfold H
    split <;> omega
  exact (show H (H (3 ^ 63 * (4 * u) + 1)) = 3 ^ 63 * (3 * u) + 1 by rw [h1, h2])

theorem endpoint_iterated_return (k u : Nat) :
    orbit (2 * k) (Z (4 ^ k * u)) = Z (3 ^ k * u) := by
  induction k generalizing u with
  | zero => simp [orbit]
  | succ k ih =>
    have hi : 4 ^ (k + 1) * u = 4 * (4 ^ k * u) := by
      simp only [Nat.pow_succ', Nat.mul_assoc]
    have ht : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [ht, orbit_add, hi, endpoint_four_to_three]
    have hm : 3 * (4 ^ k * u) = 4 ^ k * (3 * u) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [hm, ih]
    simp only [Nat.pow_succ, Nat.mul_assoc]

theorem cplus_cross_parameter_identity (r s : CPlusSeed)
    (hr : r ∈ cplusSeeds) (hs : s ∈ cplusSeeds) (k u : Nat) :
    orbit (r.steps + 2 * k) (N r.residue (cplusScale r * (4 ^ k * u))) =
      orbit s.steps (N s.residue (cplusScale s * (3 ^ k * u))) := by
  rw [Nat.add_comm r.steps, orbit_add, cplus_common_endpoint r hr,
    cplus_common_endpoint s hs]
  exact endpoint_iterated_return k u

/-- Only the parameter moves already established here; this is not the full Meets relation. -/
inductive ParameterLink : Nat → Nat → Prop where
  | refl (u : Nat) : ParameterLink u u
  | scale (u : Nat) : ParameterLink (4 * u) (3 * u)
  | symm {u v : Nat} : ParameterLink u v → ParameterLink v u
  | trans {u v w : Nat} : ParameterLink u v → ParameterLink v w → ParameterLink u w

theorem parameter_link_sound {u v : Nat} (h : ParameterLink u v) :
    Meets (Z u) (Z v) := by
  induction h with
  | refl u => exact meets_refl _
  | scale u => exact ⟨2, 0, endpoint_four_to_three u⟩
  | symm _ ih => exact meets_symm ih
  | trans _ _ ih1 ih2 => exact meets_trans ih1 ih2

theorem parameter_link_preserves_zero {u v : Nat} (h : ParameterLink u v) :
    u = 0 ↔ v = 0 := by
  induction h with
  | refl u => rfl
  | scale u => omega
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem positive_parameter_not_linked_to_zero (u : Nat) (hu : 0 < u) :
    ¬ ParameterLink u 0 := by
  intro h
  have hz := (parameter_link_preserves_zero h).mpr rfl
  omega


theorem h_weighted_lower_bound (n : Nat) :
    (if n % 2 = 0 then 1 else 3) * n ≤ 2 * H n := by
  by_cases he : n % 2 = 0
  · simp only [H, he, ite_true, Nat.one_mul]
    omega
  · simp only [H, he, ite_false]
    omega

/-- The positive additive contributions cannot reduce the multiplicative term. -/
theorem orbit_weighted_lower_bound (h n : Nat) :
    3 ^ oddSteps h n * n ≤ 2 ^ h * orbit h n := by
  induction h generalizing n with
  | zero => simp [oddSteps, orbit]
  | succ h ih =>
    have hp : 3 ^ oddSteps (h + 1) n =
        3 ^ oddSteps h (H n) * (if n % 2 = 0 then 1 else 3) := by
      by_cases he : n % 2 = 0 <;>
        simp only [oddSteps, he, ite_true, ite_false, Nat.add_zero, Nat.mul_one, Nat.pow_succ]
    calc
      3 ^ oddSteps (h + 1) n * n
          = 3 ^ oddSteps h (H n) * ((if n % 2 = 0 then 1 else 3) * n) := by
            rw [hp, Nat.mul_assoc]
      _ ≤ 3 ^ oddSteps h (H n) * (2 * H n) :=
        Nat.mul_le_mul_left _ (h_weighted_lower_bound n)
      _ = 2 * (3 ^ oddSteps h (H n) * H n) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ 2 * (2 ^ h * orbit h (H n)) := Nat.mul_le_mul_left 2 (ih (H n))
      _ = 2 ^ (h + 1) * orbit (h + 1) n := by
        rw [orbit_succ_first, Nat.pow_succ]
        simp only [Nat.mul_comm, Nat.mul_left_comm]

theorem terminating_prefix_contracts (h n : Nat) (hn : 1 < n)
    (ha : orbit h n = 1) : 3 ^ oddSteps h n < 2 ^ h := by
  have hl := orbit_weighted_lower_bound h n
  rw [ha, Nat.mul_one] at hl
  have hp : 0 < 3 ^ oddSteps h n := Nat.pow_pos (by decide)
  have hs := Nat.mul_lt_mul_of_pos_left hn hp
  simp only [Nat.mul_one] at hs
  exact Nat.lt_of_lt_of_le hs hl

/-- A certified endpoint anchor supplies an exact affine parameter return. -/
theorem endpoint_anchor_affine_return (b h o : Nat)
    (ha : orbit h (Z b) = 1) (ho : oddSteps h (Z b) = o) (w : Nat) :
    orbit h (Z (2 ^ h * w + b)) = Z (3 ^ o * w) := by
  have hin : Z (2 ^ h * w + b) = 2 ^ h * (3 ^ 63 * w) + Z b := by
    unfold Z
    grind
  rw [hin, orbit_affine_lift, ha, ho]
  unfold Z
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem endpoint_anchor_affine_descent (b h o : Nat) (hb : 0 < b)
    (ha : orbit h (Z b) = 1) (ho : oddSteps h (Z b) = o) (w : Nat) :
    3 ^ o * w < 2 ^ h * w + b ∧ Meets (Z (2 ^ h * w + b)) (Z (3 ^ o * w)) := by
  have hn : 1 < Z b := by unfold Z; omega
  have hc := terminating_prefix_contracts h (Z b) hn ha
  rw [ho] at hc
  have hm := Nat.mul_le_mul_right w (Nat.le_of_lt hc)
  exact ⟨by omega, ⟨h, 0, endpoint_anchor_affine_return b h o ha ho w⟩⟩

theorem endpoint_anchor_one :
    orbit 485 (Z 1) = 1 ∧ oddSteps 485 (Z 1) = 243 := by decide +kernel

theorem endpoint_anchor_two :
    orbit 486 (Z 2) = 1 ∧ oddSteps 486 (Z 2) = 243 := by decide +kernel

theorem endpoint_anchor_three :
    orbit 485 (Z 3) = 1 ∧ oddSteps 485 (Z 3) = 242 := by decide +kernel

theorem endpoint_one_affine_return (w : Nat) :
    orbit 485 (Z (2 ^ 485 * w + 1)) = Z (3 ^ 243 * w) :=
  endpoint_anchor_affine_return 1 485 243 endpoint_anchor_one.1 endpoint_anchor_one.2 w

theorem endpoint_two_affine_return (w : Nat) :
    orbit 486 (Z (2 ^ 486 * w + 2)) = Z (3 ^ 243 * w) :=
  endpoint_anchor_affine_return 2 486 243 endpoint_anchor_two.1 endpoint_anchor_two.2 w

theorem endpoint_three_affine_return (w : Nat) :
    orbit 485 (Z (2 ^ 485 * w + 3)) = Z (3 ^ 242 * w) :=
  endpoint_anchor_affine_return 3 485 242 endpoint_anchor_three.1 endpoint_anchor_three.2 w

theorem endpoint_anchor_residue_descent (b h o u : Nat) (hb : 0 < b)
    (ha : orbit h (Z b) = 1) (ho : oddSteps h (Z b) = o)
    (hr : u % (2 ^ h) = b) : ∃ v : Nat, v < u ∧ Meets (Z u) (Z v) := by
  have hs := Nat.mod_add_div u (2 ^ h)
  rw [hr, Nat.add_comm] at hs
  obtain ⟨hlt, hm⟩ := endpoint_anchor_affine_descent b h o hb ha ho (u / (2 ^ h))
  exact ⟨3 ^ o * (u / (2 ^ h)), by simpa only [hs] using hlt,
    by simpa only [hs] using hm⟩

theorem endpoint_multiple_four_descent (u : Nat) (hu : 0 < u) (hr : u % 4 = 0) :
    ∃ v : Nat, v < u ∧ Meets (Z u) (Z v) := by
  have hs : 4 * (u / 4) = u := by omega
  refine ⟨3 * (u / 4), by omega, 2, 0, ?_⟩
  have h := endpoint_four_to_three (u / 4)
  simpa only [hs, orbit_zero] using h

def EndpointKnownDescent (u : Nat) : Prop :=
  u % 4 = 0 ∨ u % (2 ^ 485) = 1 ∨ u % (2 ^ 486) = 2 ∨ u % (2 ^ 485) = 3

theorem endpoint_known_descent_earlier (u : Nat) (hu : 0 < u)
    (hk : EndpointKnownDescent u) : ∃ v : Nat, v < u ∧ Meets (Z u) (Z v) := by
  rcases hk with h0 | h1 | h2 | h3
  · exact endpoint_multiple_four_descent u hu h0
  · exact endpoint_anchor_residue_descent 1 485 243 u (by decide)
      endpoint_anchor_one.1 endpoint_anchor_one.2 h1
  · exact endpoint_anchor_residue_descent 2 486 243 u (by decide)
      endpoint_anchor_two.1 endpoint_anchor_two.2 h2
  · exact endpoint_anchor_residue_descent 3 485 242 u (by decide)
      endpoint_anchor_three.1 endpoint_anchor_three.2 h3

def EndpointEarlier : Prop :=
  ∀ u : Nat, 0 < u → ∃ v : Nat, v < u ∧ Meets (Z u) (Z v)

def EndpointResidualEarlier : Prop :=
  ∀ u : Nat, 0 < u → ¬ EndpointKnownDescent u →
    ∃ v : Nat, v < u ∧ Meets (Z u) (Z v)

theorem endpoint_anchored_of_earlier (hd : EndpointEarlier) : EndpointAnchored := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases hz : u = 0
    · subst u
      exact meets_refl 1
    · obtain ⟨v, hv, hm⟩ := hd u (by omega)
      exact meets_trans hm (ih v hv)

theorem endpoint_earlier_of_anchored (ha : EndpointAnchored) : EndpointEarlier := by
  intro u hu
  exact ⟨0, hu, ha u⟩

theorem collatz_iff_endpoint_earlier : Collatz ↔ EndpointEarlier :=
  collatz_iff_endpoint_anchored.trans
    ⟨endpoint_earlier_of_anchored, endpoint_anchored_of_earlier⟩

theorem endpoint_earlier_iff_residual : EndpointEarlier ↔ EndpointResidualEarlier := by
  constructor
  · intro h u hu _
    exact h u hu
  · intro h u hu
    by_cases hk : EndpointKnownDescent u
    · exact endpoint_known_descent_earlier u hu hk
    · exact h u hu hk

/-- Conditional closure: its single residual hypothesis is an explicit argument. -/
theorem collatz_iff_endpoint_residual : Collatz ↔ EndpointResidualEarlier :=
  collatz_iff_endpoint_earlier.trans endpoint_earlier_iff_residual

theorem collatz_of_endpoint_residual (h : EndpointResidualEarlier) : Collatz :=
  collatz_iff_endpoint_residual.mpr h

theorem endpoint_residual_representative (u : Nat) :
    ∃ v : Nat, v ≤ u ∧ (v = 0 ∨ ¬ EndpointKnownDescent v) ∧ Meets (Z u) (Z v) := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases hz : u = 0
    · exact ⟨u, Nat.le_refl u, Or.inl hz, meets_refl _⟩
    · by_cases hk : EndpointKnownDescent u
      · obtain ⟨v, hv, hm⟩ := endpoint_known_descent_earlier u (by omega) hk
        obtain ⟨w, hw, hr, hvw⟩ := ih v hv
        exact ⟨w, by omega, hr, meets_trans hm hvw⟩
      · exact ⟨u, Nat.le_refl u, Or.inr hk, meets_refl _⟩

/-- A finite verified interval closes only with descent for every larger parameter. -/
theorem collatz_of_endpoint_finite_base (B : Nat)
    (base : ∀ u : Nat, u ≤ B → Terminates (Z u))
    (descent : ∀ u : Nat, B < u → ∃ v : Nat, v < u ∧ Meets (Z u) (Z v)) : Collatz := by
  apply collatz_iff_endpoint_anchored.mpr
  intro u
  apply (terminates_iff_meets_one _).mp
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases hb : u ≤ B
    · exact base u hb
    · obtain ⟨v, hv, hm⟩ := descent u (by omega)
      exact terminates_of_meets hm (ih v hv)

theorem endpoint_five_outside_known_descent : ¬ EndpointKnownDescent 5 := by
  unfold EndpointKnownDescent
  decide +kernel

theorem endpoint_finite_base_three : ∀ u : Nat, u ≤ 3 → Terminates (Z u) := by
  intro u hu
  have hc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨485, endpoint_anchor_one.1⟩
  · exact ⟨486, endpoint_anchor_two.1⟩
  · exact ⟨485, endpoint_anchor_three.1⟩

theorem collatz_of_endpoint_tail_descent
    (h : ∀ u : Nat, 3 < u → ∃ v : Nat, v < u ∧ Meets (Z u) (Z v)) : Collatz :=
  collatz_of_endpoint_finite_base 3 endpoint_finite_base_three h

/-- Precisely the finite collection of arithmetic moves supplied by these certificates. -/
inductive EndpointArithmeticLink : Nat → Nat → Prop where
  | refl (u : Nat) : EndpointArithmeticLink u u
  | scale (w : Nat) : EndpointArithmeticLink (4 * w) (3 * w)
  | anchorOne (w : Nat) : EndpointArithmeticLink (2 ^ 485 * w + 1) (3 ^ 243 * w)
  | anchorTwo (w : Nat) : EndpointArithmeticLink (2 ^ 486 * w + 2) (3 ^ 243 * w)
  | anchorThree (w : Nat) : EndpointArithmeticLink (2 ^ 485 * w + 3) (3 ^ 242 * w)
  | symm {u v : Nat} : EndpointArithmeticLink u v → EndpointArithmeticLink v u
  | trans {u v w : Nat} : EndpointArithmeticLink u v → EndpointArithmeticLink v w →
      EndpointArithmeticLink u w

theorem endpoint_arithmetic_link_sound {u v : Nat} (h : EndpointArithmeticLink u v) :
    Meets (Z u) (Z v) := by
  induction h with
  | refl u => exact meets_refl _
  | scale w => exact ⟨2, 0, endpoint_four_to_three w⟩
  | anchorOne w => exact ⟨485, 0, endpoint_one_affine_return w⟩
  | anchorTwo w => exact ⟨486, 0, endpoint_two_affine_return w⟩
  | anchorThree w => exact ⟨485, 0, endpoint_three_affine_return w⟩
  | symm _ ih => exact meets_symm ih
  | trans _ _ ih1 ih2 => exact meets_trans ih1 ih2

theorem endpoint_affine_moves_connect_one_to_zero : EndpointArithmeticLink 1 0 := by
  simpa only [Nat.mul_zero, Nat.zero_add] using EndpointArithmeticLink.anchorOne 0

/-- This invariant concerns the finite arithmetic rule set, not all Collatz meetings. -/
theorem endpoint_arithmetic_link_preserves_five {u v : Nat}
    (h : EndpointArithmeticLink u v) : u = 5 ↔ v = 5 := by
  induction h with
  | refl u => rfl
  | scale w => omega
  | anchorOne w => omega
  | anchorTwo w => omega
  | anchorThree w => omega
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem endpoint_affine_moves_do_not_connect_five_to_zero :
    ¬ EndpointArithmeticLink 5 0 := by
  intro h
  have hf := (endpoint_arithmetic_link_preserves_five h).mp rfl
  omega

#print axioms terminating_prefix_contracts
#print axioms endpoint_anchor_affine_return
#print axioms endpoint_anchor_affine_descent
#print axioms endpoint_anchor_one
#print axioms endpoint_anchor_two
#print axioms endpoint_anchor_three
#print axioms endpoint_known_descent_earlier
#print axioms endpoint_residual_representative
#print axioms collatz_iff_endpoint_residual
#print axioms collatz_of_endpoint_residual
#print axioms collatz_of_endpoint_finite_base
#print axioms endpoint_finite_base_three
#print axioms endpoint_arithmetic_link_sound
#print axioms endpoint_affine_moves_connect_one_to_zero
#print axioms endpoint_affine_moves_do_not_connect_five_to_zero
#print axioms odd_meets_ternary_residue
#print axioms endpoint_progression_sufficient
#print axioms cplus_group_connection_iff
#print axioms collatz_iff_endpoint_anchored
#print axioms collatz_iff_one_cplus_family_anchored
#print axioms collatz_iff_all_cplus_groups_anchored
#print axioms endpoint_iterated_return
#print axioms cplus_cross_parameter_identity
#print axioms parameter_link_sound
#print axioms positive_parameter_not_linked_to_zero
#print axioms orbit_affine_lift
#print axioms cplus_seed_certificates
#print axioms cplus_common_endpoint
#print axioms cplus_interfamily_meets
#print axioms cplus_subprogression_descent
#print axioms q_in_cplus
#print axioms collatz_iff_cplus_termination

#print axioms q_three_step_return
#print axioms q_iterated_return
#print axioms q_iterated_descent
#print axioms q_merge_then_strip_orbit
#print axioms q_merge_then_strip_descent
#print axioms known_descent_earlier
#print axioms progression_residual_representative
#print axioms collatz_iff_residual_earlier
#print axioms least_bad_index_restrictions
#print axioms meets_equivalence
#print axioms q_nine_steps
#print axioms q_eleven_steps
#print axioms q_anchor
#print axioms merge30_pair
#print axioms q_neighbor_residue_family
#print axioms e_anchor
#print axioms progression_sufficient
#print axioms collatz_of_anchored_progression
#print axioms collatz_iff_anchored_progression
#print axioms collatz_iff_neighbor_identity
#print axioms collatz_iff_earlier_representative
#print axioms counterexample13_survives
#print axioms universal_thirteen_block_exclusion_false

end CollatzAP

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name && info.isTheorem then
      let deps ← Lean.collectAxioms name
      for dep in deps do
        unless allowed.contains dep do
          throwError "Unapproved dependency {dep} in {name}"
      checked := checked + 1
    if !env.isImportedConst name && info.isAxiom then
      throwError "New logical postulate: {name}"
  if checked < 30 then
    throwError "Audit did not find the expected development"
  logInfo m!"THEOREMS_AUDITED={checked}"
  logInfo "AXIOM_AUDIT=PASS_STANDARD_LEAN_AXIOMS_ONLY"
  logInfo "PROGRESSION_SUFFICIENCY=PROVED"
  logInfo "ANCHOR_6139=PROVED_81_SHORTCUT_STEPS"
  logInfo "CONDITIONAL_CLOSURE=PROVED"
  logInfo "THIRTY_STEP_MERGE_IDENTITY=PROVED"
  logInfo "Q_NEIGHBOR_RESIDUE_FAMILY=PROVED"
  logInfo "Q_NINE_TO_EIGHT_DESCENT=PROVED"
  logInfo "Q_ARBITRARY_ITERATED_RETURN=PROVED"
  logInfo "Q_MERGE_THEN_STRIP_DESCENT=PROVED"
  logInfo "THREE_RESIDUE_DESCENT_FAMILIES=PROVED"
  logInfo "FINITE_REDUCTION_TO_RESIDUAL_INDICES=PROVED"
  logInfo "RESIDUAL_DESCENT_EQUIVALENT_TO_COLLATZ=PROVED"
  logInfo "LEAST_BAD_INDEX_RESIDUE_RESTRICTIONS=PROVED"
  logInfo "CPLUS_34_SEED_CERTIFICATES=PROVED"
  logInfo "ARBITRARY_FINITE_PARITY_LIFT=PROVED"
  logInfo "CPLUS_COMMON_ENDPOINT_SUBPROGRESSIONS=PROVED"
  logInfo "CPLUS_INTERFAMILY_MEETING=PROVED"
  logInfo "CPLUS_SUBPROGRESSION_STRICT_DESCENT=PROVED"
  logInfo "Q_INSIDE_FROZEN_CPLUS=PROVED"
  logInfo "COLLATZ_IFF_CPLUS_TERMINATION=PROVED"
  logInfo "ARBITRARY_TERNARY_RESIDUE_REPRESENTATIVE=PROVED"
  logInfo "COMMON_ENDPOINT_PROGRESSION_SUFFICIENCY=PROVED"
  logInfo "GROUP_CONNECTION_IFF_ENDPOINT_CONNECTION=PROVED"
  logInfo "COLLATZ_IFF_COMMON_ENDPOINT_ANCHORED=PROVED"
  logInfo "COLLATZ_IFF_ONE_SCALED_CPLUS_FAMILY_ANCHORED=PROVED"
  logInfo "COLLATZ_IFF_ALL_CPLUS_GROUPS_ANCHORED=PROVED"
  logInfo "CPLUS_CROSS_PARAMETER_IDENTITY=PROVED"
  logInfo "SCALING_MOVES_PRESERVE_ZERO_PARAMETER=PROVED"
  logInfo "TERMINATING_PREFIX_MULTIPLIER_CONTRACTION=PROVED"
  logInfo "ENDPOINT_ANCHOR_AFFINE_RETURN=PROVED"
  logInfo "ENDPOINT_ANCHOR_AFFINE_STRICT_DESCENT=PROVED"
  logInfo "ENDPOINT_ANCHOR_ONE=PROVED_485_STEPS_243_ODD_BRANCHES"
  logInfo "ENDPOINT_ANCHOR_TWO=PROVED_486_STEPS_243_ODD_BRANCHES"
  logInfo "ENDPOINT_ANCHOR_THREE=PROVED_485_STEPS_242_ODD_BRANCHES"
  logInfo "FOUR_ENDPOINT_DESCENT_FAMILIES=PROVED"
  logInfo "ENDPOINT_FINITE_REDUCTION_TO_RESIDUAL_PARAMETERS=PROVED"
  logInfo "COLLATZ_IFF_ENDPOINT_RESIDUAL_EARLIER=PROVED"
  logInfo "ENDPOINT_SINGLE_HYPOTHESIS_CONDITIONAL_CLOSURE=PROVED"
  logInfo "FINITE_BASE_PLUS_UNIFORM_TAIL_DESCENT_CLOSURE=PROVED"
  logInfo "ENDPOINT_BASE_ZERO_THROUGH_THREE=PROVED"
  logInfo "AFFINE_MOVES_CONNECT_ONE_TO_ZERO=PROVED"
  logInfo "AFFINE_RULES_LEAVE_PARAMETER_FIVE_ISOLATED=PROVED"
  logInfo "ENDPOINT_RESIDUAL_EARLIER=NOT_PROVED"
  logInfo "ALL_CPLUS_GROUPS_ANCHORED=NOT_PROVED"
  logInfo "CPLUS_ALL_PARAMETERS_COVERED=NOT_PROVED"
  logInfo "OPEN_HYPOTHESIS=ENDPOINT_RESIDUAL_EARLIER"
  logInfo "EQUIVALENT_OPEN_HYPOTHESIS=FOR_ALL_U_Z_U_MEETS_ONE"
  logInfo "UNCONDITIONAL_COLLATZ=NOT_PROVED"
