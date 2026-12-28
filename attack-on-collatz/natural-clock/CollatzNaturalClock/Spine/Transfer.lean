import CollatzNaturalClock.Spine.Mass

namespace CollatzNaturalClock

set_option autoImplicit false
set_option maxHeartbeats 800000

theorem ord_add (n a b : ℕ) : ord n (a+b) = ord (ord n a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change step (ord n (a+b)) = step (ord (ord n a) b)
    rw [ih]

theorem step_double (x : ℕ) : step (2*x) = x := by
  rw [step, if_pos (show 2*x%2=0 by omega)]
  omega

/-- The suffix starting at a shortcut vertex retains its odd multiplier. -/
theorem segment_ratio (x i k : ℕ) (h : i ≤ k) :
    3 ^ oddCount x k * (2^i * site x i) ≤
    3 ^ oddCount x i * (2^k * site x k) := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have hs : 3^(site x k % 2) * site x k ≤ 2 * shortcut (site x k) := by
      by_cases he : site x k % 2 = 0
      · rw [shortcut, if_pos he, he, pow_zero, one_mul]
        omega
      · rw [shortcut, if_neg he, show site x k % 2 = 1 by omega, pow_one]
        omega
    rw [oddCount, pow_add, pow_succ (2 : ℕ) k,
      show site x (k+1) = shortcut (site x k) by rfl]
    calc
      _ = 3^(site x k % 2) * (3^oddCount x k * (2^i * site x i)) := by ac_rfl
      _ ≤ 3^(site x k % 2) * (3^oddCount x i * (2^k * site x k)) :=
        Nat.mul_le_mul_left _ ih
      _ = 3^oddCount x i * 2^k * (3^(site x k % 2) * site x k) := by ac_rfl
      _ ≤ 3^oddCount x i * 2^k * (2 * shortcut (site x k)) :=
        Nat.mul_le_mul_left _ hs
      _ = _ := by ac_rfl

theorem Row.ratio {e m d x : ℕ} (a : Row e m d x) (i : ℕ) (hi : i ≤ 2*m) :
    3 * (2^i * site x i) ≤ 4 * (3^oddCount x i * x) := by
  have hs := segment_ratio x i (2*m) hi
  rw [a.terminal, a.odds, pow_mul (2 : ℕ) 2 m] at hs
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (3 : ℕ)^(m-d) by positivity)
  calc
    _ = 3 * (3^(m-d) * (2^i * site x i)) := by ac_rfl
    _ ≤ 3 * (3^oddCount x i * (4^m * 2^e)) := Nat.mul_le_mul_left 3 hs
    _ = 3^oddCount x i * (3 * (4^m * 2^e)) := by ac_rfl
    _ ≤ 3^oddCount x i * (4 * (3^(m-d) * x)) := Nat.mul_le_mul_left _ a.lo
    _ = _ := by ac_rfl

def Margin (n j u : ℕ) : Prop := 6 * 4^j * u^3 < 3^j * n^3

/-- Six initial halvings leave enough margin for every omitted spike.
    A factor of six pays for doubling the value one step earlier. -/
private theorem padded_vertex {x u i r : ℕ} (hx : 0 < x)
    (h : 3 * (2^i * u) ≤ 4 * (3^r * x)) (hb : 2*r ≤ i+1) :
    Margin (64*x) (6+(i+r)) u := by
  have h₁ : 3 * (2^(i+r) * u) ≤ 4 * (6^r * x) := by
    calc
      _ = 2^r * (3 * (2^i * u)) := by rw [pow_add]; ac_rfl
      _ ≤ 2^r * (4 * (3^r * x)) := Nat.mul_le_mul_left _ h
      _ = _ := by rw [show (6:ℕ) = 2*3 by decide, mul_pow]; ac_rfl
  have h₂ : (6^r : ℕ)^3 ≤ 6^(i+r) * 36 := by
    rw [← pow_mul, show (36:ℕ) = 6^2 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc : 27 * (4^(i+r) * u^3) ≤ 2304 * (3^(i+r) * x^3) := by
    have hex : ((2 : ℕ)^(i+r))^3 = 2^(i+r)*4^(i+r) := by
      rw [← pow_mul, Nat.mul_comm (i+r) 3, pow_mul,
        show (2:ℕ)^3 = 2*4 by decide, mul_pow]
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (2:ℕ)^(i+r) by positivity)
    calc
      _ = (3 * (2^(i+r) * u))^3 := by
        rw [mul_pow (3 : ℕ) _ 3, mul_pow (2^(i+r) : ℕ) u 3, hex]
        ring
      _ ≤ (4 * (6^r * x))^3 := Nat.pow_le_pow_left h₁ 3
      _ = 64 * (6^r)^3 * x^3 := by ring
      _ ≤ 64 * (6^(i+r) * 36) * x^3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₂)
      _ = _ := by rw [show (6:ℕ) = 2*3 by decide, mul_pow]; ring
  have hp : 0 < 3^(i+r) * x^3 := by positivity
  unfold Margin
  rw [pow_add (4 : ℕ) 6, pow_add (3 : ℕ) 6, mul_pow]
  linarith only [hc, hp]

theorem Row.margin {e m d x : ℕ} (a : Row e m d x) (i : ℕ) (hi : i ≤ 2*m) :
    Margin (64*x) (6+(i + oddCount x i)) (site x i) := by
  have h := a.high 0 (by omega)
  change 1 < x at h
  exact padded_vertex (by omega) (a.ratio i hi) (a.imbalance i hi)

end CollatzNaturalClock
