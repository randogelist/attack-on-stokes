import CollatzDeltaOne.ShortCut.Prefix.Spine.Budget

/-! Cancel the common power of two before specializing q and a. The
fixed exponents enter only in theorem applications. No giant numeral
needs to be expanded by a normalization tactic. -/
namespace CollatzDeltaOne.ShortCut.Prefix
set_option autoImplicit false
set_option maxHeartbeats 850000

def numerator (q l : ℕ) : ℕ := 99 * (2*l)^q
def denominator (q l : ℕ) : ℕ := 2000 * 4^(q*l)

def reducedTop (q a : ℕ) : ℕ := 11 * 3^(a*q+2)
def reducedBottom (q a : ℕ) : ℕ := 125 * 2^(q*(2*3^a-1)+4)

theorem top_factor (q a : ℕ) :
    numerator q (3^a) = 2^q * reducedTop q a := by
  unfold numerator reducedTop
  rw [mul_pow, ← pow_mul, pow_add (3:ℕ) (a*q) 2]
  ring

private theorem bottom_power (q l : ℕ) (hl : 1 ≤ l) :
    4^(q*l) = (2:ℕ)^q * 2^(q*(2*l-1)) := by
  have he : 2*(q*l) = q + q*(2*l-1) := by
    calc
      _ = q * ((2*l-1)+1) := by rw [show 2*l-1+1 = 2*l by omega]; ring
      _ = _ := by ring
  rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, he, pow_add]

theorem bottom_factor (q a : ℕ) :
    denominator q (3^a) = 2^q * reducedBottom q a := by
  have hl : 1 ≤ (3:ℕ)^a := one_le_pow₀ (by decide)
  unfold denominator reducedBottom
  rw [bottom_power q (3^a) hl, pow_add (2:ℕ) (q*(2*3^a-1)) 4]
  ring

private theorem cancel_test (z A B d X y b k : ℕ) (hz : 0 < z) :
    Test (z*A) (z*B) d X y b k ↔ Test A B d X y b k := by
  unfold Test
  apply and_congr_right
  intro _
  rw [Nat.mul_assoc z A, show k * ((d+1)*y + X) * (z*B) =
    z * (k * ((d+1)*y + X) * B) by ring]
  constructor
  · intro h
    by_contra! hle
    exact (not_lt_of_ge (Nat.mul_le_mul_left z hle)) h
  · intro h
    exact mul_lt_mul_of_pos_left h hz

/-- Pointwise equivalence including equality on the strict boundary. -/
theorem reduced_test (q a d X y b k : ℕ) :
    Test (numerator q (3^a)) (denominator q (3^a)) d X y b k ↔
      Test (reducedTop q a) (reducedBottom q a) d X y b k := by
  rw [top_factor, bottom_factor]
  exact cancel_test _ _ _ _ _ _ _ _ (pow_pos (by decide : 0 < (2:ℕ)) q)

/-- In this range the allowed slack pays for the entire threshold.
The argument is uniform in the actual number of successes, even zero. -/
theorem covered_precision (q l d X y : ℕ) (hl : 1 ≤ l) (hx : 0 < X)
    (hd : d < 5 * 2^(q*l)) :
    Test (numerator q l) (denominator q l) d X y 10 3 := by
  have hh : numerator q l * (d+1) * 11 < 3 * denominator q l :=
    strict_budget q l (d+1) hl hd
  refine ⟨by decide,?_⟩
  calc
    _ = numerator q l * (d+1) * 11 * X := by ring
    _ < 3 * denominator q l * X := mul_lt_mul_of_pos_right hh hx
    _ = 3 * X * denominator q l := by ring
    _ ≤ 3 * ((d+1)*y + X) * denominator q l :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.le_add_left _ _))

/-- This tail is symbolic. Its guard never needs to be evaluated on the
path from a bounded multiplier to the explicit density theorem. -/
def ReducedTail (q a : ℕ) (c : Counter) : Prop :=
  ∀ d : ℕ, 5 * 2^(q*3^a) ≤ d → ∃ j T b k : ℕ, d ≤ j ∧
    Test (reducedTop q a) (reducedBottom q a) d (2^j) (c (2^j) T) b k

theorem tests_iff_tail (q a : ℕ) (c : Counter) :
    Tests (numerator q (3^a)) (denominator q (3^a)) c ↔ ReducedTail q a c := by
  constructor
  · intro h d _
    obtain ⟨j,T,b,k,ht⟩ := h d
    obtain ⟨hj,hh⟩ := (checkTuple_iff _ _ _ _ _ _ _ _).mp ht
    exact ⟨j,T,b,k,hj,(reduced_test q a _ _ _ _ _).mp hh⟩
  · intro h d
    by_cases hd : 5 * 2^(q*3^a) ≤ d
    · obtain ⟨j,T,b,k,hj,ht⟩ := h d hd
      exact ⟨j,T,b,k,(checkTuple_iff _ _ _ _ _ _ _ _).mpr
        ⟨hj,(reduced_test q a _ _ _ _ _).mpr ht⟩⟩
    · refine ⟨d,0,10,3,(checkTuple_iff _ _ _ _ _ _ _ _).mpr ⟨le_rfl,?_⟩⟩
      exact covered_precision q (3^a) d (2^d) (c (2^d) 0)
        (one_le_pow₀ (by decide)) (pow_pos (by decide) _) (lt_of_not_ge hd)

-- Match the public scale expressions before substituting the large exponents.
private theorem scale_bound (q l m : ℕ) (hl : 1 ≤ l) (hm : m ≤ q) :
    numerator q l * m * 11 ≤ 3 * denominator q l :=
  budget_of_le_q q l m hl hm

private theorem scale_shift (q l k : ℕ) (hl : 1 ≤ l) (hk : k ≤ q) :
    numerator q l * 2^k * 11 ≤ 3 * denominator q l :=
  budget_shift_small q l k hl hk

private theorem scale_length : 1 ≤ L := by
  unfold L
  exact one_le_pow₀ (by decide : 1 ≤ (3 : ℕ))

/-- The project specialization requires only a small multiplier comparison. -/
theorem project_scale (m : ℕ) (hm : m ≤ 2^40) :
    numerator Q L * m * 11 ≤ 3 * denominator Q L :=
  scale_bound Q L m scale_length hm

/-- Only the 75-bit exponent is computed. The outer power stays symbolic. -/
theorem project_top_exponent : (2^34 : ℕ)*Q + 2 = 18889465931478580854786 := by
  unfold Q
  decide

/-- Linear arithmetic in l. The specialization at L uses this identity
without passing L to a numeric simplifier. -/
theorem project_bottom_exponent (l : ℕ) (hl : 1 ≤ l) :
    Q*(2*l-1)+4 = 2199023255552*l - 1099511627772 := by
  rw [show Q = 1099511627776 by unfold Q; decide]
  omega

theorem project_shift (k : ℕ) (hk : k ≤ 2^40) :
    numerator Q L * 2^k * 11 ≤ 3 * denominator Q L :=
  scale_shift Q L k scale_length hk

end CollatzDeltaOne.ShortCut.Prefix
