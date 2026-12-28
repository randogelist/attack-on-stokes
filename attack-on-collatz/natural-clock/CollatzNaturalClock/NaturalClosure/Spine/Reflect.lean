import CollatzNaturalClock.NaturalClosure.Spine.Prefix

namespace CollatzNaturalClock.BX106a

open CollatzNaturalClock.BX106

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A reversed path starting at height a stays nonnegative and ends at zero. -/
private def lands (n a : ℕ) (u : ℕ → ℕ) : Prop :=
  u (2*n) + a = n ∧ ∀ i : ℕ, i ≤ n → i ≤ u (2*i) + a

private noncomputable def hit (n a : ℕ) (u : ℕ → ℕ) : ℕ := by
  classical
  exact if lands n a u then 1 else 0

private noncomputable def paths (n a : ℕ) : ℕ := walk n (hit n a)

private theorem lands_iff (n a w : ℕ) :
    lands n a (suffix (2*n) w) ↔ valid n a w := by
  have he : suffix (2*n) w (2*n) = oddCount w (2*n) := by
    simp [suffix, oddCount]
  unfold lands valid
  rw [he]
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨ht, ?_⟩
    intro i hi
    have hu := h (n-i) (Nat.sub_le _ _)
    unfold suffix at hu
    rw [show 2*n - 2*(n-i) = 2*i by omega] at hu
    have hm := odd_mono w (show 2*i ≤ 2*n by omega)
    omega
  · rintro ⟨ht,h⟩
    refine ⟨ht, ?_⟩
    intro i hi
    have hu := h (n-i) (Nat.sub_le _ _)
    unfold suffix
    rw [show 2*n - 2*i = 2*(n-i) by omega]
    omega

private theorem paths_card (n a : ℕ) : paths n a = (completions n a).card := by
  classical
  calc
    _ = ∑ w ∈ Finset.range (4^n), if valid n a w then 1 else 0 := by
      unfold paths walk
      refine Finset.sum_congr rfl ?_
      intro w _
      simp only [hit, lands_iff]
    _ = _ := by
      unfold completions
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

/-- The first pair moves the initial height by x+y−1. -/
private theorem step_lands (n a b x y : ℕ) (u : ℕ → ℕ)
    (hb : a+x+y = b+1) :
    lands (n+1) a (push x (push y u)) ↔ lands n b u := by
  unfold lands
  rw [show 2*(n+1) = 2*n+1+1 by omega, push, push]
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨by omega, ?_⟩
    intro i hi
    have hl := h (i+1) (by omega)
    rw [show 2*(i+1) = 2*i+1+1 by omega, push, push] at hl
    omega
  · rintro ⟨ht,h⟩
    refine ⟨by omega, ?_⟩
    intro i hi
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      rw [show 2*(i+1) = 2*i+1+1 by omega, push, push]
      have := h i (by omega)
      omega

private theorem branch (n a b x y : ℕ) (hb : a+x+y = b+1) :
    walk n (fun u => hit (n+1) a (push x (push y u))) = paths n b := by
  classical
  unfold paths walk
  refine Finset.sum_congr rfl ?_
  intro w _
  change hit (n+1) a (push x (push y (suffix (2*n) w))) = hit n b (suffix (2*n) w)
  simp only [hit, step_lands n a b x y (suffix (2*n) w) hb]

private theorem boundary (n : ℕ) :
    walk n (fun u => hit (n+1) 0 (push 0 (push 0 u))) = 0 := by
  classical
  unfold walk
  apply Finset.sum_eq_zero
  intro w _
  have hn : ¬lands (n+1) 0 (push 0 (push 0 (suffix (2*n) w))) := by
    intro h
    have h₁ := h.2 1 (by omega)
    change 1 ≤ 0 + (0 + suffix (2*n) w 0) + 0 at h₁
    simp [suffix] at h₁
  change hit (n+1) 0 (push 0 (push 0 (suffix (2*n) w))) = 0
  unfold hit
  exact if_neg hn

private theorem paths_zero (n : ℕ) :
    paths (n+1) 0 = 2 * paths n 0 + paths n 1 := by
  change walk (n+1) (hit (n+1) 0) = _
  rw [split_pair, boundary n, branch n 0 0 0 1 rfl,
    branch n 0 0 1 0 rfl, branch n 0 1 1 1 rfl]
  omega

private theorem paths_succ (n a : ℕ) :
    paths (n+1) (a+1) = paths n a + 2 * paths n (a+1) + paths n (a+2) := by
  change walk (n+1) (hit (n+1) (a+1)) = _
  rw [split_pair, branch n (a+1) a 0 0 rfl, branch n (a+1) (a+1) 0 1 rfl,
    branch n (a+1) (a+1) 1 0 rfl, branch n (a+1) (a+2) 1 1 rfl]
  omega

private def bin (n a : ℕ) : ℕ := (2*n).choose (n+a)

private theorem pascal (j i : ℕ) :
    (j+1).choose (i+1) = j.choose i + j.choose (i+1) :=
  Nat.choose_succ_succ j i

private theorem bin_zero (n : ℕ) :
    bin (n+1) 0 = 2 * bin n 0 + 2 * bin n 1 := by
  unfold bin
  simp only [Nat.add_zero]
  rw [show 2*(n+1) = 2*n+1+1 by omega,
    pascal (2*n+1) n,
    Nat.choose_symm_of_eq_add (show 2*n+1 = n+(n+1) by omega),
    pascal (2*n) n]
  omega

private theorem bin_succ (n a : ℕ) :
    bin (n+1) (a+1) = bin n a + 2 * bin n (a+1) + bin n (a+2) := by
  unfold bin
  rw [show 2*(n+1) = 2*n+1+1 by omega, show n+1+(a+1) = n+a+1+1 by omega,
    pascal (2*n+1) (n+a+1), pascal (2*n) (n+a), pascal (2*n) (n+a+1)]
  change ((2*n).choose (n+a) + (2*n).choose (n+a+1)) +
      ((2*n).choose (n+a+1) + (2*n).choose (n+a+1+1)) =
    (2*n).choose (n+a) + 2 * (2*n).choose (n+a+1) + (2*n).choose (n+a+1+1)
  omega

private theorem initial (a : ℕ) : paths 0 a = bin 0 a := by
  classical
  have hh : lands 0 a (suffix 0 0) ↔ a = 0 := by
    constructor
    · intro h
      simpa [suffix] using h.1
    · intro ha
      refine ⟨by simp [suffix, ha], ?_⟩
      intro i hi
      exact hi.trans (Nat.zero_le _)
  have he : paths 0 a = if a = 0 then 1 else 0 := by
    change (∑ z ∈ Finset.range 1, hit 0 a (suffix 0 z)) = _
    rw [Finset.sum_range_one]
    simp only [hit, hh]
  rw [he]
  cases a with
  | zero => rfl
  | succ a =>
    rw [if_neg (Nat.succ_ne_zero a)]
    exact (Nat.choose_eq_zero_of_lt (show 2*0 < 0+(a+1) by omega)).symm

/-- The two-step reflected count solves the same recurrence as the
    constrained word count, including the absorbing boundary at −1. -/
private theorem paths_reflected (n a : ℕ) :
    paths n a + bin n (a+2) = bin n a := by
  induction n generalizing a with
  | zero =>
    have hh : bin 0 (a+2) = 0 := Nat.choose_eq_zero_of_lt (show 2*0 < 0+(a+2) by omega)
    rw [initial, hh, add_zero]
  | succ n ih =>
    cases a with
    | zero =>
      change paths (n+1) 0 + bin (n+1) (1+1) = bin (n+1) 0
      rw [paths_zero, bin_succ n 1, bin_zero]
      have h₀ : paths n 0 + bin n (1+1) = bin n 0 := ih 0
      have h₁ := ih 1
      omega
    | succ a =>
      change paths (n+1) (a+1) + bin (n+1) (a+2+1) = bin (n+1) (a+1)
      rw [paths_succ, bin_succ n (a+2), bin_succ n a]
      have h₀ := ih a
      have h₁ : paths n (a+1) + bin n (a+2+1) = bin n (a+1) := ih (a+1)
      have h₂ := ih (a+2)
      omega

theorem reflection (n a : ℕ) :
    (completions n a).card + (2*n).choose (n+a+2) = (2*n).choose (n+a) := by
  rw [← paths_card, show n+a+2 = n+(a+2) by omega]
  exact paths_reflected n a

end CollatzNaturalClock.BX106a
