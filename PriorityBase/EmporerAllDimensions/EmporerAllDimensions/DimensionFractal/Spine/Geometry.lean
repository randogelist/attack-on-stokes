import EmporerAllDimensions.DimensionFractal.Spine.Counts
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A limit set on the real unit square

An address comes with a bounded sequence of tails. The first tail is
the coordinate itself. At a shared edge every valid coding is allowed.
-/

set_option autoImplicit false
noncomputable section

namespace EmporerAllDimensions.DimensionFractal

abbrev Digits := ℕ → Fin 3

def address (i : Digits) : ℕ → ℕ
  | 0 => 0
  | r+1 => 3 * address i r + (i r).val

theorem address_lt (i : Digits) (r : ℕ) : address i r < 3^r := by
  induction r with
  | zero => simp [address]
  | succ r ih =>
    rw [address, pow_succ]
    have := (i r).isLt
    omega

abbrev Allowed (i j : Fin 3) : Prop := j.val = 0 ∨ i.val = 2

theorem address_test (i j : Digits) (r : ℕ) :
    J (address i r) (address j r) = 1 ↔ ∀ k < r, Allowed (i k) (j k) := by
  induction r with
  | zero =>
    simp [address, show J 0 0 = 1 by decide]
  | succ r ih =>
    rw [address, address, J_ternary, J_digit]
    by_cases h : Allowed (i r) (j r)
    · rw [if_pos h, mul_one, ih]
      constructor
      · intro hp k hk
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with ht | rfl
        · exact hp k ht
        · exact h
      · exact fun hp k hk => hp k (Nat.lt_succ_of_lt hk)
    · rw [if_neg h, mul_zero]
      exact iff_of_false zero_ne_one (fun hp => h (hp r (Nat.lt_succ_self r)))

def Trajectory (i : Digits) (X : ℕ → ℝ) : Prop :=
  ∀ k, 0 ≤ X k ∧ X k ≤ 1 ∧ 3 * X k = ((i k).val : ℝ) + X (k+1)

def carpet : Set (ℝ × ℝ) :=
  {p | ∃ (i j : Digits) (X Y : ℕ → ℝ),
    X 0 = p.1 ∧ Y 0 = p.2 ∧ Trajectory i X ∧ Trajectory j Y ∧
    ∀ k, Allowed (i k) (j k)}

theorem inside {x y : ℝ} (h : (x,y) ∈ carpet) :
    (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1) := by
  obtain ⟨i, j, X, Y, hx, hy, hi, hj, _⟩ := h
  change X 0 = x at hx
  change Y 0 = y at hy
  rw [← hx, ← hy]
  exact ⟨⟨(hi 0).1, (hi 0).2.1⟩, ⟨(hj 0).1, (hj 0).2.1⟩⟩

theorem origin_mem : ((0:ℝ), (0:ℝ)) ∈ carpet := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Trajectory]
  · simp [Trajectory]
  · exact fun _ => Or.inl rfl

theorem Trajectory.scale {i : Digits} {X : ℕ → ℝ} (h : Trajectory i X) (r : ℕ) :
    3^r * X 0 = (address i r : ℝ) + X r := by
  induction r with
  | zero => simp [address]
  | succ r ih =>
    rw [pow_succ', mul_assoc, ih, address, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [mul_add, (h r).2.2, add_assoc]

/-- Every coded point lies in an occupied closed grid square at every depth. -/
theorem grid_cover {x y : ℝ} (h : (x,y) ∈ carpet) (r : ℕ) :
    ∃ m n : ℕ, m < 3^r ∧ n < 3^r ∧ J m n = 1 ∧
      (m : ℝ) ≤ 3^r * x ∧ 3^r * x ≤ (m : ℝ) + 1 ∧
      (n : ℝ) ≤ 3^r * y ∧ 3^r * y ≤ (n : ℝ) + 1 := by
  obtain ⟨i, j, X, Y, hx, hy, hi, hj, ha⟩ := h
  refine ⟨address i r, address j r, address_lt i r, address_lt j r,
    (address_test i j r).mpr (fun k _ => ha k), ?_⟩
  change X 0 = x at hx
  change Y 0 = y at hy
  rw [← hx, ← hy, hi.scale, hj.scale]
  exact ⟨le_add_of_nonneg_right (hi r).1, add_le_add_right (hi r).2.1 _,
    le_add_of_nonneg_right (hj r).1, add_le_add_right (hj r).2.1 _⟩

def push {α : Type} (x : α) (X : ℕ → α) : ℕ → α
  | 0 => x
  | k+1 => X k

theorem prepend_digit {i : Digits} {X : ℕ → ℝ} (hi : Trajectory i X)
    (a : Fin 3) (x : ℝ) (hx : 3*x = (a.val : ℝ) + X 0) :
    Trajectory (push a i) (push x X) := by
  intro k
  cases k with
  | zero =>
    have h₁ : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
    have h₂ : (a.val : ℝ) ≤ 2 := by
      have ha : a.val ≤ 2 := by omega
      exact_mod_cast ha
    exact ⟨by change 0 ≤ x; linarith only [hx, h₁, (hi 0).1],
      by change x ≤ 1; linarith only [hx, h₂, (hi 0).2.1], hx⟩
  | succ k => exact hi k

/-- The five similarities, in the form 3x = a + u and 3y = b + v. -/
theorem self_similar (x y : ℝ) :
    (x,y) ∈ carpet ↔ ∃ (a b : Fin 3) (u v : ℝ),
      J a.val b.val = 1 ∧ (u,v) ∈ carpet ∧
      3*x = (a.val : ℝ) + u ∧ 3*y = (b.val : ℝ) + v := by
  constructor
  · rintro ⟨i, j, X, Y, hx, hy, hi, hj, ha⟩
    change X 0 = x at hx
    change Y 0 = y at hy
    rw [← hx, ← hy]
    refine ⟨i 0, j 0, X 1, Y 1, ?_, ?_, (hi 0).2.2, (hj 0).2.2⟩
    · rw [J_digit, if_pos (ha 0)]
    · exact ⟨fun k => i (k+1), fun k => j (k+1), fun k => X (k+1),
        fun k => Y (k+1), rfl, rfl, fun k => hi (k+1), fun k => hj (k+1),
        fun k => ha (k+1)⟩
  · rintro ⟨a, b, u, v, hab, huv, hx, hy⟩
    obtain ⟨i, j, X, Y, hu, hv, hi, hj, ha⟩ := huv
    change X 0 = u at hu
    change Y 0 = v at hv
    rw [← hu] at hx
    rw [← hv] at hy
    refine ⟨push a i, push b j, push x X, push y Y, rfl, rfl,
      prepend_digit hi a x hx, prepend_digit hj b y hy, ?_⟩
    intro k
    cases k with
    | zero =>
      change Allowed a b
      by_contra hn
      rw [J_digit, if_neg hn] at hab
      exact zero_ne_one hab
    | succ k => exact ha k

/-- Exact grid exponent for every positive depth. -/
theorem grid_exponent (r : ℕ) (hr : r ≠ 0) :
    Real.log (cells J r : ℝ) / Real.log ((3:ℝ)^r) = Real.log 5 / Real.log 3 := by
  have hn : (r:ℝ) ≠ 0 := by exact_mod_cast hr
  rw [J_cells, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow,
    mul_div_mul_left _ _ hn]

end EmporerAllDimensions.DimensionFractal

end
