import Mathlib

/-!
The fixed horizon Fourier split. The count h and the bit index i are
absolute, while n is the remaining horizon. A one at position i contributes
phase (root i)^(3^h), and a zero contributes 1. The endpoint mark can be
any function of the final count. There is only one stopped transform for
all final counts above the conductor together.
-/

namespace CollatzDeltaOne.ShortCut.Marked
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev Phase := ℕ → ℕ → ℂ

/-- Fair expectation of the product of phases times a final count test. -/
def eval (p : Phase) (f : ℕ → ℂ) : ℕ → ℕ → ℕ → ℂ
  | 0, _, h => f h
  | n+1, i, h =>
      (eval p f n (i+1) h + p i h * eval p f n (i+1) (h+1)) / 2

/-- Pay as soon as the count reaches k. The payoff sees the unused length.
If k has not been reached by the horizon the payoff is zero. -/
def stop (p : Phase) (k : ℕ) (pay : ℕ → ℂ) : ℕ → ℕ → ℕ → ℂ
  | 0, _, h => if h = k then pay 0 else 0
  | n+1, i, h =>
      if h = k then pay (n+1)
      else (stop p k pay n (i+1) h + p i h * stop p k pay n (i+1) (h+1)) / 2

/-- Probability that at most u ones have occurred by the horizon,
including the current count h. -/
def chance (u : ℕ) : ℕ → ℕ → ℝ
  | 0, h => if h ≤ u then 1 else 0
  | n+1, h => (chance u n h + chance u n (h+1)) / 2

theorem chance_bounds (u n h : ℕ) : 0 ≤ chance u n h ∧ chance u n h ≤ 1 := by
  induction n generalizing h with
  | zero => simp only [chance]; split <;> norm_num
  | succ n ih =>
    obtain ⟨hl,hu⟩ := ih h
    obtain ⟨hl',hu'⟩ := ih (h+1)
    rw [chance]
    constructor <;> linarith

theorem stop_at (p : Phase) (k : ℕ) (f : ℕ → ℂ) (n i : ℕ) :
    stop p k f n i k = f n := by
  cases n <;> simp [stop]

/-- Cutting a finite binary tree at its kth one. -/
theorem at_count (p : Phase) (k : ℕ) (f pay : ℕ → ℂ)
    (below : ∀ h, h < k → f h = 0)
    (after : ∀ n i, eval p f n i k = pay n)
    (n i h : ℕ) (hh : h ≤ k) :
    eval p f n i h = stop p k pay n i h := by
  induction n generalizing i h with
  | zero =>
    rcases hh.eq_or_lt with rfl | hl
    · rw [stop_at, after]
    · simp [eval, stop, hl.ne, below h hl]
  | succ n ih =>
    rcases hh.eq_or_lt with rfl | hl
    · rw [stop_at, after]
    · rw [eval, stop, if_neg hl.ne, ih (i+1) h hl.le, ih (i+1) (h+1) hl]

private theorem eval_add (p : Phase) (f g : ℕ → ℂ) (n i h : ℕ) :
    eval p (fun k => f k + g k) n i h = eval p f n i h + eval p g n i h := by
  induction n generalizing i h with
  | zero => rfl
  | succ n ih =>
    simp only [eval, ih]
    ring

private theorem eval_sum (p : Phase) (S : Finset ℕ) (f : ℕ → ℕ → ℂ) (n i h : ℕ) :
    eval p (fun k => ∑ j ∈ S, f j k) n i h = ∑ j ∈ S, eval p (f j) n i h := by
  induction n generalizing i h with
  | zero => rfl
  | succ n ih =>
    simp only [eval, ih, mul_sum, ← Finset.sum_div, sum_add_distrib]

def upper (v u h : ℕ) : ℂ := if v ≤ h ∧ h ≤ u then 1 else 0

def atom (k : ℕ) (z : ℂ) (h : ℕ) : ℂ := if k = h then z else 0

private theorem after_upper (p : Phase) (v u : ℕ)
    (trivialPhase : ∀ i h, v ≤ h → p i h = 1)
    (n i h : ℕ) (hh : v ≤ h) :
    eval p (upper v u) n i h = (chance u n h : ℂ) := by
  induction n generalizing i h with
  | zero => by_cases hl : h ≤ u <;> simp [eval, upper, chance, hh, hl]
  | succ n ih =>
    rw [eval, trivialPhase i h hh, one_mul, ih (i+1) h hh, ih (i+1) (h+1) (by omega), chance]
    push_cast
    <;> rfl

private theorem after_miss (p : Phase) (k : ℕ) (z : ℂ)
    (n i h : ℕ) (hh : k < h) : eval p (atom k z) n i h = 0 := by
  induction n generalizing i h with
  | zero => simp [eval, atom, hh.ne]
  | succ n ih =>
    rw [eval, ih (i+1) h hh, ih (i+1) (h+1) (by omega)]
    ring

private theorem after_atom (p : Phase) (k : ℕ) (z : ℂ) (n i : ℕ) :
    eval p (atom k z) n i k = z / 2^n := by
  induction n generalizing i with
  | zero => simp [eval, atom]
  | succ n ih =>
    rw [eval, ih, after_miss p k z n (i+1) (k+1) (by omega),
      mul_zero, add_zero, pow_succ]
    field_simp
    <;> ring

/-- Only the final counts in this interval can carry a nontrivial mark. -/
def visible (lo hi v digits : ℕ) : Finset ℕ :=
  (Icc lo hi).filter (fun k => k < v ∧ v ≤ k + digits)

/-- Fourier weight for the pulled-back marked law at order 3^v.
The character on the endpoint is supplied by mark. -/
def payoff (lo hi v digits : ℕ) (mark : ℕ → ℂ) (k : ℕ) : ℂ :=
  if lo ≤ k ∧ k ≤ hi ∧ v ≤ k + digits then
    if v ≤ k then 1 else mark k
  else 0

private theorem split_payoff (lo hi v digits : ℕ) (mark : ℕ → ℂ) (hv : lo ≤ v) :
    payoff lo hi v digits mark =
      fun h => upper v hi h + ∑ k ∈ visible lo hi v digits, atom k (mark k) h := by
  funext h
  unfold atom
  rw [Finset.sum_ite_eq']
  simp only [visible, mem_filter, mem_Icc, payoff, upper]
  split_ifs <;> first | rfl | (exfalso; omega) | ring

theorem visible_card (lo hi v digits : ℕ) :
    (visible lo hi v digits).card ≤ digits := by
  have hs : visible lo hi v digits ⊆ Ico (v-digits) v := by
    intro k hk
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hk
    exact mem_Ico.mpr ⟨by omega, h₁⟩
  have hc := card_le_card hs
  rw [Nat.card_Ico] at hc
  omega

/-- All offsets of a complete turn disappear at this conductor. -/
def digit (root : ℕ → ℂ) (i h : ℕ) : ℂ := root i ^ (3^h : ℕ)

theorem digit_trivial {root : ℕ → ℂ} {v : ℕ}
    (hr : ∀ i, root i ^ (3^v : ℕ) = 1) (i h : ℕ) (hh : v ≤ h) :
    digit root i h = 1 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hh
  unfold digit
  rw [pow_add (3:ℕ), pow_mul, hr, one_pow]

/-- At most digits extra stopped transforms are needed. The unrestricted
upper part costs just one transform, independently of hi and n. -/
theorem fixed_length_split {root : ℕ → ℂ} {lo hi v digits : ℕ} (mark : ℕ → ℂ)
    (hr : ∀ i, root i ^ (3^v : ℕ) = 1) (hv : lo ≤ v)
    (n i h : ℕ) (hh : h ≤ lo) :
    eval (digit root) (payoff lo hi v digits mark) n i h =
      stop (digit root) v (fun l => (chance hi l v : ℂ)) n i h +
      ∑ k ∈ visible lo hi v digits,
        stop (digit root) k (fun l => mark k / 2^l) n i h := by
  rw [split_payoff lo hi v digits mark hv, eval_add, eval_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine at_count _ _ _ _ ?_ ?_ n i h (hh.trans hv)
    · intro a ha
      simp [upper, not_le.mpr ha]
    · exact fun l j => after_upper _ _ _ (digit_trivial hr) l j v le_rfl
  · refine sum_congr rfl ?_
    intro k hk
    have hl := (mem_Icc.mp (mem_filter.mp hk).1).1
    refine at_count _ _ _ _ ?_ (after_atom _ _ _) n i h (hh.trans hl)
    intro a ha
    simp [atom, ha.ne']

/-- The extra loss is independent of the horizon and of the width of
the original count window. Each input is an estimate on a stopped law. -/
theorem fixed_length_bound {root : ℕ → ℂ} {lo hi v digits : ℕ} (mark : ℕ → ℂ)
    (hr : ∀ i, root i ^ (3^v : ℕ) = 1) (hv : lo ≤ v)
    (n i h : ℕ) (hh : h ≤ lo) {B : ℝ} (hb : 0 ≤ B)
    (hhigh : ‖stop (digit root) v (fun l => (chance hi l v : ℂ)) n i h‖ ≤ B)
    (hlow : ∀ k ∈ visible lo hi v digits,
      ‖stop (digit root) k (fun l => mark k / 2^l) n i h‖ ≤ B) :
    ‖eval (digit root) (payoff lo hi v digits mark) n i h‖ ≤
      ((digits : ℝ) + 1) * B := by
  let S := visible lo hi v digits
  let f := fun k : ℕ => stop (digit root) k (fun l => mark k / 2^l) n i h
  have hc : (S.card : ℝ) ≤ digits := Nat.cast_le.mpr (visible_card lo hi v digits)
  have he : ‖∑ k ∈ S, f k‖ ≤ (digits : ℝ) * B := by
    calc
      _ ≤ ∑ k ∈ S, ‖f k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ S, B := sum_le_sum hlow
      _ = (S.card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hb
  rw [fixed_length_split mark hr hv n i h hh]
  exact (norm_add_le _ _).trans ((add_le_add hhigh he).trans_eq (by ring))

end
end CollatzDeltaOne.ShortCut.Marked
