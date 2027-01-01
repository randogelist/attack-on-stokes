-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Lift

/-! A summable cost over an arbitrary number of threefold increases in height. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

variable {a B M P n k m t j : ℕ}

def foot (k t : ℕ) := 3 ^ (k ^ 2 + t + 1)
def gate (k t : ℕ) := 2 ^ (128 * k) * foot k t
def span (k : ℕ) := 8 * k + 4

theorem gate_eq (k t : ℕ) : gate k t = 3 ^ t * gate k 0 := by
  unfold gate foot
  rw [show k ^ 2 + t + 1 = t + (k ^ 2 + 0 + 1) by omega, pow_add]
  ring

theorem gate_inc (k t : ℕ) : gate k (t + 1) = 3 * gate k t := by
  rw [gate_eq k (t + 1), pow_succ', mul_assoc, ← gate_eq]

theorem gate_ge (k t : ℕ) : foot k t ≤ gate k t :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem foot_pos (k t : ℕ) : 0 < foot k t := by unfold foot; positivity
theorem gate_pos (k t : ℕ) : 0 < gate k t := (foot_pos ..).trans_le (gate_ge ..)

theorem foot_big (hk : k = 2 ^ j) (big : 2 ^ 40 ≤ k) (t : ℕ) :
    2 ^ (312 * j) ≤ foot k t := by
  have h : j < k := by rw [hk]; exact Nat.lt_two_pow_self
  have h1 : 312 * j ≤ k ^ 2 + t + 1 := by
    have := Nat.mul_le_mul (show 312 ≤ k by omega) h.le
    rw [sq]
    omega
  exact (Nat.pow_le_pow_right (by decide) h1).trans (Nat.pow_le_pow_left (by decide) _)

theorem gate_period (k t : ℕ) : 3 ^ (k ^ 2 + t + 1) ∣ gate k t := dvd_mul_left _ _

theorem gate_small (big : 2 ^ 40 ≤ k) :
    3 * (2 ^ (4 * k) * (3 * gate k 0)) ≤ 2 ^ (4 * k ^ 2) := by
  have hx : 3 ^ (k ^ 2 + 0 + 1) ≤ 2 ^ (2 * (k ^ 2 + 0 + 1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hu : 2 * (k ^ 2 + 0 + 1) + (4 * k + 128 * k) + 4 ≤ 4 * k ^ 2 := by
    have h : 1000 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k (by omega)
    omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) hu)
  rw [pow_add, pow_add, pow_add _ (4 * k)]
  unfold gate foot
  calc
    _ = 3 ^ (k ^ 2 + 0 + 1) * (2 ^ (4 * k) * 2 ^ (128 * k)) * 9 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hx) (by decide)

private theorem climb (ha : 0 < a) (hb : B ≤ a) (hm : 92000 ≤ m)
    (hd : 3 ^ (m + 1) ∣ a) (ht : 3 * (3 ^ t * a) ≤ P) (hk : 2 ^ 40 ≤ M) (hM : M ^ 2 ≤ m) :
    observe B M (m + t) (6 * P) (cross (3 ^ t * a)) + 2500000 / ((m + t : ℕ) : ℝ) ≤
      observe B M m (6 * P) (cross a) + 2500000 / (m : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ha' : 0 < 3 ^ t * a := by positivity
    have hb' := hb.trans (Nat.le_mul_of_pos_left a (by positivity : 0 < 3 ^ t))
    have hd' : 3 ^ (m + t + 1) ∣ 3 ^ t * a := by
      rw [show m + t + 1 = t + (m + 1) by omega, pow_add]
      exact Nat.mul_dvd_mul_left _ hd
    rw [pow_succ', mul_assoc] at ht
    have hp : 3 * (3 ^ t * a) ≤ P := by omega
    have hs := lift_one ha' hb' hp (show 92000 ≤ m + t by omega) hd' hk
      (hM.trans (Nat.le_add_right _ _))
    have he : 2500000 / ((m + t + 1 : ℕ) : ℝ) ^ 2 + 2500000 / ((m + t + 1 : ℕ) : ℝ)
        ≤ 2500000 / ((m + t : ℕ) : ℝ) := by
      have h1 : 0 < m + t := by omega
      rw [Nat.cast_add (m + t) 1, Nat.cast_one]
      field_simp
      nlinarith
    specialize ih hp
    rw [← Nat.add_assoc, pow_succ', mul_assoc]
    linarith only [ih, hs, he]

theorem climb_bound (hj : 1 ≤ j) (hk : k = 2 ^ j) (big : 2 ^ 40 ≤ k)
    (ht : 3 * gate k t ≤ P) :
    observe (2 ^ (312 * j)) k (k ^ 2) (6 * P) (cross (gate k t)) ≤
      15000000 / ((k ^ 2 : ℕ) : ℝ) := by
  have large : 92000 ≤ k ^ 2 := by
    have := Nat.pow_le_pow_left big 2
    omega
  have kp : 0 < k ^ 2 := by omega
  have small : 2 * (3 * gate k 0) ≤ 2 ^ (4 * k ^ 2) := by
    have h := Nat.le_mul_of_pos_left (3 * gate k 0) (by positivity : 0 < 2 ^ (4 * k))
    exact le_trans (by omega) (gate_small big)
  have b0 := base_interval hj hk big rfl
    (show 0 < 3 * gate k 0 from Nat.mul_pos (by decide) (gate_pos ..))
    (dvd_mul_of_dvd_right ((pow_dvd_pow 3 (show k ^ 2 ≤ k ^ 2 + 0 + 1 by omega)).trans
      (gate_period k 0)) 3)
    small
  have start := (cross_base (gate k 0) _ _ _ (6 * P)).trans b0
  have hi := climb (gate_pos k 0) ((foot_big hk big 0).trans (gate_ge ..)) large
    (gate_period k 0) (t := t) (P := P) (by rwa [← gate_eq]) big le_rfl
  rw [← gate_eq] at hi
  have htr := observe_prec (gate_pos k t)
    ((pow_dvd_pow 3 (Nat.le_succ (k ^ 2 + t))).trans (gate_period k t))
    (Nat.le_add_right (k ^ 2) t) (test_cross _) (2 ^ (312 * j)) k (6 * P)
  have hlow := (abs_le.mp htr).1
  have hc := full_band large (Nat.le_add_right (k ^ 2) t)
  have hsm : 1500000 / ((k ^ 2 : ℕ) : ℝ) ^ 2 ≤ 1500000 / ((k ^ 2 : ℕ) : ℝ) := by
    have hp : (1 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := by exact_mod_cast kp
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have hn : (0 : ℝ) ≤ 2500000 / ((k ^ 2 + t : ℕ) : ℝ) := by positivity
  have hp : (0 : ℝ) ≤ 1 / ((k ^ 2 : ℕ) : ℝ) := by positivity
  simp only [div_eq_mul_inv] at hi hn hsm start hc hp ⊢
  linarith only [hi, hn, start, hlow, hc, hsm, hp]

end CollatzLocal.Power
end
