import Mathlib

namespace HilbertXII.RayIdentification

set_option autoImplicit false

variable {I : Type*}

/-- Rational centers and a common positive error budget for a family of
positive real values. -/
structure Windows (x : I → ℝ) (ε : ℚ) (c : I → ℚ) : Prop where
  radius_pos : 0 < ε
  center_pos : ∀ i, 4 * ε < c i
  approx : ∀ i, |x i - (c i : ℝ)| < (ε : ℝ)
  separated : ∀ i j, i ≠ j → 6 * ε < |c i - c j|

/-- A finite collection of positive real bounds admits a common positive
rational lower bound. This includes the empty collection. -/
private theorem common_radius {J : Type*} (s : Finset J) (d : J → ℝ)
    (hd : ∀ i, 0 < d i) :
    ∃ q : ℚ, 0 < q ∧ ∀ i ∈ s, (q : ℝ) < d i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨q, hq, hb⟩ := ih
    have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (lt_min (hd a) hq')
    refine ⟨r, by exact_mod_cast hr, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with h | h
    · subst i
      exact lt_of_lt_of_le hr' (min_le_left _ _)
    · exact lt_trans (lt_of_lt_of_le hr' (min_le_right _ _)) (hb i h)

private theorem rat_abs_le {a b t : ℚ} :
    |a - b| ≤ t ↔ |(a : ℝ) - (b : ℝ)| ≤ (t : ℝ) := by
  rw [abs_le, abs_le]
  constructor <;> intro h <;> exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-- The diagonal bounds ensure positivity. The remaining bounds allow
for independent rounding of the two centers. -/
theorem windows_exist [Fintype I] (x : I → ℝ) (hp : ∀ i, 0 < x i)
    (hi : Function.Injective x) :
    ∃ ε : ℚ, ∃ c : I → ℚ, Windows x ε c := by
  classical
  let d : I × I → ℝ := fun p =>
    if p.1 = p.2 then x p.1 / 5 else |x p.1 - x p.2| / 8
  have hd : ∀ p, 0 < d p := by
    rintro ⟨i, j⟩
    change 0 < (if i = j then x i / 5 else |x i - x j| / 8)
    by_cases h : i = j
    · rw [if_pos h]
      exact div_pos (hp i) (by norm_num)
    · rw [if_neg h]
      have hne : x i ≠ x j := fun e => h (hi e)
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨ε, hε, hb⟩ := common_radius Finset.univ d hd
  have hε' : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hc : ∀ i, ∃ q : ℚ, |x i - (q : ℝ)| < (ε : ℝ) := by
    intro i
    obtain ⟨q, hl, hu⟩ := exists_rat_btwn
      (show x i - (ε : ℝ) < x i + (ε : ℝ) by linarith only [hε'])
    exact ⟨q, abs_lt.mpr ⟨by linarith only [hu], by linarith only [hl]⟩⟩
  choose c hclose using hc
  refine ⟨ε, c, hε, ?_, hclose, ?_⟩
  · intro i
    have h := hb (i, i) (Finset.mem_univ _)
    change (ε : ℝ) < (if i = i then x i / 5 else |x i - x i| / 8) at h
    rw [if_pos rfl] at h
    have hpos : 4 * (ε : ℝ) < (c i : ℝ) := by
      linarith only [h, (abs_lt.mp (hclose i)).2]
    exact_mod_cast hpos
  · intro i j hij
    have h := hb (i, j) (Finset.mem_univ _)
    change (ε : ℝ) < (if i = j then x i / 5 else |x i - x j| / 8) at h
    rw [if_neg hij] at h
    by_contra hbad
    have hsmall := rat_abs_le.mp (le_of_not_gt hbad)
    push_cast at hsmall
    have hrev := hclose j
    rw [abs_sub_comm] at hrev
    linarith only [h, hsmall, hclose i, hrev, abs_sub_le (x i) (c i : ℝ) (x j),
      abs_sub_le (c i : ℝ) (c j : ℝ) (x j)]

variable {x : I → ℝ} {ε : ℚ} {c : I → ℚ}

private theorem real_separation (w : Windows x ε c) {i j : I} (h : i ≠ j) :
    6 * (ε : ℝ) < |(c i : ℝ) - (c j : ℝ)| := by
  by_contra hbad
  apply (not_le_of_gt (w.separated i j h))
  apply rat_abs_le.mpr
  push_cast
  exact le_of_not_gt hbad

/-- The real observation selects exactly the true index. -/
theorem Windows.decode (w : Windows x ε c) {a b : I} {y : ℝ}
    (hy : |y - x a| ≤ (ε : ℝ)) :
    |y - (c b : ℝ)| ≤ 2 * (ε : ℝ) ↔ b = a := by
  have ha : |y - (c a : ℝ)| ≤ 2 * (ε : ℝ) := by
    linarith only [hy, w.approx a, abs_sub_le y (x a) (c a : ℝ)]
  constructor
  · intro hb
    by_contra hba
    have he : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast w.radius_pos
    rw [abs_sub_comm] at hb
    linarith only [he, ha, hb, real_separation w hba, abs_sub_le (c b : ℝ) y (c a : ℝ)]
  · intro hba
    rw [hba]
    exact ha

/-- With a second approximation to the observation, the final test
compares only rational numbers. -/
theorem Windows.rational_decode (w : Windows x ε c) {a b : I} {y : ℝ} {q : ℚ}
    (hy : |y - x a| ≤ (ε : ℝ)) (hq : |(q : ℝ) - y| < (ε : ℝ) / 2) :
    |q - c b| < 3 * ε ↔ b = a := by
  have he : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast w.radius_pos
  have hq' : |(q : ℝ) - (c a : ℝ)| < 3 * (ε : ℝ) := by
    have ha := (w.decode (b := a) hy).mpr rfl
    linarith only [he, hq, ha, abs_sub_le (q : ℝ) y (c a : ℝ)]
  constructor
  · intro h
    by_contra hba
    have hb := rat_abs_le.mp (le_of_lt h)
    push_cast at hb
    rw [abs_sub_comm] at hb
    linarith only [hq', hb, real_separation w hba,
      abs_sub_le (c b : ℝ) (q : ℝ) (c a : ℝ)]
  · intro hba
    rw [hba]
    have hr := abs_lt.mp hq'
    exact abs_lt.mpr ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩

end HilbertXII.RayIdentification
