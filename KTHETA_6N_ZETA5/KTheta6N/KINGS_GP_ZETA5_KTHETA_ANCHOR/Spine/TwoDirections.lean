import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
BX26. We divide the two scalar forms by the common positive factor n^6.
The coefficient hypotheses come from the deleted-node minors in BX25.
The two estimates at the series value are analytic inputs, stated separately
from the coefficient identities and the extraction of rational endpoints.
-/
namespace KThetaAnchor.TwoDirections

/-- h are the coefficients before deletion and a after deleting the pole 64.
The minor inequality is the two-row Toeplitz minor with the two columns
consecutive. The ratio bound allows any R with R (8 - 1/n)^2 ≥ 64. -/
structure Coefficients where
  h : ℕ → ℚ
  a : ℕ → ℚ
  R : ℚ
  h0 : h 0 = 1
  a0 : a 0 = 1
  recH : ∀ i, h (i+1) = 64 * h i + a (i+1)
  nonneg : ∀ i, 0 ≤ a i
  minor : ∀ i j, i ≤ j → a i * a (j+1) ≤ a (i+1) * a j
  one_le : 1 ≤ R
  ratio : ∀ i, 64 * a i ≤ R * a (i+1)

namespace Coefficients

variable (c : Coefficients)

def delta (k : ℕ) : ℚ := c.h (k+1) ^ 2 - c.h k * c.h (k+2)

def loss (k : ℕ) : ℚ := ((k : ℚ) + 2) * c.R ^ (k+1)

theorem h_lower (k : ℕ) : (64 : ℚ)^k ≤ c.h k := by
  induction k with
  | zero => simp [c.h0]
  | succ k ih =>
    rw [pow_succ, c.recH k]
    linarith only [ih, c.nonneg (k+1)]

theorem h_pos (k : ℕ) : 0 < c.h k :=
  lt_of_lt_of_le (by positivity) (c.h_lower k)

theorem h_upper (k : ℕ) : c.h k ≤ ((k : ℚ) + 1) * c.R^k * c.a k := by
  have hr : 0 < c.R := lt_of_lt_of_le zero_lt_one c.one_le
  induction k with
  | zero => simp [c.h0, c.a0]
  | succ k ih =>
    have hp : (1 : ℚ) ≤ c.R ^ (k+1) := one_le_pow₀ c.one_le
    calc
      c.h (k+1) = 64 * c.h k + c.a (k+1) := c.recH k
      _ ≤ 64 * (((k : ℚ) + 1) * c.R^k * c.a k) + c.a (k+1) :=
        add_le_add (mul_le_mul_of_nonneg_left ih (by norm_num)) le_rfl
      _ = ((k : ℚ)+1) * c.R^k * (64 * c.a k) + 1 * c.a (k+1) := by ring
      _ ≤ ((k : ℚ)+1) * c.R^k * (c.R * c.a (k+1)) + c.R^(k+1) * c.a (k+1) :=
        add_le_add (mul_le_mul_of_nonneg_left (c.ratio k) (by positivity))
          (mul_le_mul_of_nonneg_right hp (c.nonneg (k+1)))
      _ = (((k+1 : ℕ) : ℚ)+1) * c.R^(k+1) * c.a (k+1) := by
        push_cast
        ring

/-- Sum the minor inequalities recursively, retaining the positive initial term. -/
theorem cross_lower (k j : ℕ) (hkj : k ≤ j) :
    (64 : ℚ)^(k+1) * c.a j ≤ c.h (k+1) * c.a j - c.h k * c.a (j+1) := by
  induction k with
  | zero =>
    have h := c.minor 0 j (Nat.zero_le j)
    rw [c.a0, one_mul] at h
    rw [c.recH 0, c.h0, pow_one]
    linarith only [h]
  | succ k ih =>
    have h := ih (by omega)
    have h' := c.minor (k+1) j hkj
    rw [c.recH (k+1)]
    calc
      _ = 64 * (64^(k+1) * c.a j) := by rw [pow_succ (64 : ℚ) (k+1)]; ring
      _ ≤ 64 * (c.h (k+1) * c.a j - c.h k * c.a (j+1)) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
      _ ≤ _ := by
        rw [c.recH k]
        linarith only [h']

theorem delta_lower (k : ℕ) : 64^(k+1) * c.a (k+1) ≤ c.delta k := by
  refine (c.cross_lower k (k+1) (by omega)).trans_eq ?_
  unfold delta
  rw [c.recH (k+1), c.recH k]
  ring

theorem second_lower (k : ℕ) :
    64^(k+1) ≤ c.loss k * (c.delta k / c.h k) := by
  have hr : 0 < c.R := lt_of_lt_of_le zero_lt_one c.one_le
  have hl : 0 ≤ c.loss k := by unfold loss; positivity
  have hstep : c.h k ≤ c.h (k+1) := by
    rw [c.recH k]
    linarith only [c.nonneg (k+1), c.h_pos k]
  have hu : c.h k ≤ c.loss k * c.a (k+1) := by
    refine hstep.trans ((c.h_upper (k+1)).trans_eq ?_)
    unfold loss
    push_cast
    ring
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (c.h_pos k)).2
  calc
    _ ≤ 64^(k+1) * (c.loss k * c.a (k+1)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = c.loss k * (64^(k+1) * c.a (k+1)) := by ring
    _ ≤ c.loss k * c.delta k := mul_le_mul_of_nonneg_left (c.delta_lower k) hl

/-- Slope in a vector (x,y), up to a common nonzero scalar. -/
def quad (k : ℕ) (x y : ℚ) : ℚ :=
  c.h k * x^2 - 2 * c.h (k+1) * x * y + c.h (k+2) * y^2

theorem slopes (k : ℕ) :
    c.quad k 1 0 = c.h k ∧
    c.quad k (c.h (k+1) / c.h k) 1 = -(c.delta k / c.h k) := by
  have h0 := (c.h_pos k).ne'
  constructor
  · simp [quad]
  · unfold quad delta
    field_simp
    <;> ring

end Coefficients

noncomputable def value (p s : ℚ) (x : ℝ) : ℝ := (p : ℝ) + (s : ℝ) * x

def small (n : ℕ) (L : ℚ) (v : ℝ) : Prop :=
  0 < v ∧ (L : ℝ) * v * 2^(8*n) < 1

/-- The factor 64^(9n) in the slopes supplies exactly the missing 54n bits. -/
theorem scaled_bound {n : ℕ} {L s : ℚ} {v : ℝ}
    (hL : 0 < L) (hs : 64^(9*n) ≤ L*s) (hv : small n L v) :
    (2 : ℝ)^(62*n) * v < (s : ℝ) := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hs' : (64 : ℝ)^(9*n) ≤ (L : ℝ) * (s : ℝ) := by exact_mod_cast hs
  have he : (2 : ℝ)^(62*n) = 64^(9*n) * 2^(8*n) := by
    rw [show (64 : ℝ) = 2^6 by norm_num, ← pow_mul, ← pow_add]
    congr 1
    omega
  apply (mul_lt_mul_iff_right₀ hL').mp
  calc
    _ = (64 : ℝ)^(9*n) * ((L : ℝ) * v * 2^(8*n)) := by rw [he]; ring
    _ < (64 : ℝ)^(9*n) := by
      exact (mul_lt_mul_of_pos_left hv.2 (by positivity : 0 < (64 : ℝ)^(9*n))).trans_eq
        (mul_one _)
    _ ≤ _ := hs'

/-- Rational zeros, strict two-sided accuracy and containment of the common
nonnegative locus. -/
def Encloses (n : ℕ) (β : ℝ) (p s q t : ℚ) : Prop :=
  ∃ l u : ℚ, (l : ℝ) < β ∧ β < (u : ℝ) ∧
    β - (l : ℝ) < 1 / 2^(62*n) ∧ (u : ℝ) - β < 1 / 2^(62*n) ∧
    ∀ x : ℝ, 0 ≤ value p s x → 0 ≤ value q t x → (l : ℝ) ≤ x ∧ x ≤ (u : ℝ)

theorem oriented {n : ℕ} {β : ℝ} {p q s t L : ℚ}
    (hL : 0 < L) (hs : 64^(9*n) ≤ L*s) (ht : 64^(9*n) ≤ L*t)
    (hp : small n L (value p s β)) (hq : small n L (value q (-t) β)) :
    Encloses n β p s q (-t) := by
  have hp' := scaled_bound hL hs hp
  have hq' := scaled_bound hL ht hq
  have hs' : 0 < (s : ℝ) := (mul_pos (by positivity : 0 < (2 : ℝ)^(62*n)) hp.1).trans hp'
  have ht' : 0 < (t : ℝ) := (mul_pos (by positivity : 0 < (2 : ℝ)^(62*n)) hq.1).trans hq'
  have h₁ := hp.1
  have h₂ := hq.1
  unfold value at h₁ h₂ hp' hq'
  rw [Rat.cast_neg] at h₂ hq'
  refine ⟨-p / s, q / t, ?_, ?_, ?_, ?_, ?_⟩
  · push_cast
    apply (div_lt_iff₀ hs').2
    rw [mul_comm β]
    linarith only [h₁]
  · push_cast
    apply (lt_div_iff₀ ht').2
    rw [mul_comm β]
    linarith only [h₂]
  · push_cast
    apply (lt_div_iff₀ (by positivity : 0 < (2 : ℝ)^(62*n))).2
    apply (mul_lt_mul_iff_right₀ hs').mp
    rw [← mul_assoc, mul_sub, mul_div_cancel₀ _ hs'.ne', mul_one]
    refine Eq.trans_lt ?_ hp'
    ring
  · push_cast
    apply (lt_div_iff₀ (by positivity : 0 < (2 : ℝ)^(62*n))).2
    apply (mul_lt_mul_iff_right₀ ht').mp
    rw [← mul_assoc, mul_sub, mul_div_cancel₀ _ ht'.ne', mul_one]
    refine Eq.trans_lt ?_ hq'
    ring
  · intro x hx hy
    unfold value at hx hy
    rw [Rat.cast_neg] at hy
    push_cast
    constructor
    · apply (div_le_iff₀ hs').2
      rw [mul_comm x]
      linarith only [hx]
    · apply (le_div_iff₀ ht').2
      rw [mul_comm x]
      linarith only [hy]

theorem bx26_readouts (c : Coefficients) {n k : ℕ} (hj : k+1 = 9*n)
    {β : ℝ} {p q ε L : ℚ} (hε : ε = 1 ∨ ε = -1)
    (hl : 64 ≤ L) (hl' : c.loss k ≤ L)
    (hp : small n L (value p (ε * c.quad k 1 0) β))
    (hq : small n L (value q (ε * c.quad k (c.h (k+1) / c.h k) 1) β)) :
    Encloses n β p (ε * c.quad k 1 0) q (ε * c.quad k (c.h (k+1) / c.h k) 1) := by
  have hL : 0 < L := by linarith only [hl]
  have hs : 64^(9*n) ≤ L * c.h k := by
    rw [← hj, pow_succ']
    exact mul_le_mul hl (c.h_lower k) (by positivity) hL.le
  have ht : 64^(9*n) ≤ L * (c.delta k / c.h k) := by
    have hr : 0 < c.R := lt_of_lt_of_le zero_lt_one c.one_le
    have hl0 : 0 < c.loss k := by unfold Coefficients.loss; positivity
    have ht0 : 0 < c.delta k / c.h k := by
      by_contra h
      have hnp := mul_nonpos_of_nonneg_of_nonpos hl0.le (le_of_not_gt h)
      exact (not_lt_of_ge ((c.second_lower k).trans hnp)) (by positivity)
    rw [← hj]
    exact (c.second_lower k).trans (mul_le_mul_of_nonneg_right hl' ht0.le)
  rw [(c.slopes k).1] at hp ⊢
  rw [(c.slopes k).2] at hq ⊢
  rcases hε with hε | hε
  · simp only [hε, one_mul] at hp hq ⊢
    exact oriented hL hs ht hp hq
  · simp only [hε, neg_one_mul, neg_neg] at hp hq ⊢
    obtain ⟨l,u,hlb,hbu,h₁,h₂,hcut⟩ := oriented hL ht hs hq hp
    exact ⟨l,u,hlb,hbu,h₁,h₂, fun x a b => hcut x b a⟩

end KThetaAnchor.TwoDirections
