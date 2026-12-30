import Mathlib

/-!
The block argument in §5 of Density-bound.md.

A history is indexed by the final start x, the time of its last large odd
source, and the length of the initial inverse prefix. The shortcut orbit
fixes the letters between any two cuts. The conclusions assume the finite
congruence test NoReturn. This file does not run the external search or
assume that its output is a proof.
-/

namespace CollatzDeltaOne.Ridge
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def address : ℕ := 231286882018804460
def period : ℕ := 3^37

/-- After d inverse moves with m marks the endpoints satisfy
    2^d * start = B + 3^m * finish. -/
inductive Offset : ℕ → ℕ → ℕ → Prop where
  | empty : Offset 0 0 0
  | unmarked {d m B : ℕ} : Offset d m B → Offset (d+1) m (2*B)
  | marked {d m B : ℕ} : Offset d m B → Offset (d+1) (m+1) (2*B+3^m)

/-- Only finitely many offsets arise at each of these lengths. The test
    compares the two addresses before dividing out any powers of three. -/
def NoReturn : Prop :=
  ∀ d m B : ℕ, 0 < d → d ≤ 358 → m ≤ 7 → Offset d m B →
    ¬ (2^d * address ≡ B + 3^m * address [MOD period])

/-- x records successive inverse values and M the cumulative marks. -/
def InverseTrace (x M : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i < n, (x (i+1) = 2*x i ∧ M (i+1) = M i) ∨
    (2*x i = 3*x (i+1)+1 ∧ M (i+1) = M i + 1)

/-- The four cumulative boundaries used by the collision proof. The
    inequalities encode 2^(-292) ≤ 3^20410 b(u) ≤ 2^55 over ℕ. -/
structure Cut (x M : ℕ → ℕ) (u : ℕ) : Prop where
  few : M u ≤ 6881
  lo : 2^u ≤ 2^292 * 3^(20410 + M u)
  hi : 3^(20410 + M u) ≤ 2^(u+55)
  before630 : M (u+30631) = M u + 498
  after630 : M (u+31261) = M u + 505
  before1671 : M (u+33072) = M u + 522
  total : M (u+34743) = M u + 531
  terminal : x (u+34743) ≡ address [MOD period]

theorem trace_offset {x M : ℕ → ℕ} {n : ℕ} (ht : InverseTrace x M n)
    (i d : ℕ) (hd : i+d ≤ n) :
    ∃ m B : ℕ, M (i+d) = M i + m ∧ Offset d m B ∧
      2^d * x i = B + 3^m * x (i+d) := by
  induction d with
  | zero => exact ⟨0, 0, by simp, Offset.empty, by simp⟩
  | succ d ih =>
    obtain ⟨m,B,hm,ho,he⟩ := ih (by omega)
    rw [Nat.add_succ]
    rcases ht (i+d) (by omega) with ⟨hx,hw⟩ | ⟨hx,hw⟩
    · refine ⟨m, 2*B, hw.trans hm, Offset.unmarked ho, ?_⟩
      rw [pow_succ' (2:ℕ) d, mul_assoc, he, hx]
      ring
    · refine ⟨m+1, 2*B+3^m, hw.trans (congrArg (· + 1) hm), Offset.marked ho, ?_⟩
      rw [pow_succ' (2:ℕ) d, mul_assoc, he]
      calc
        _ = 2*B + 3^m*(2*x (i+d)) := by ring
        _ = _ := by rw [hx, pow_succ (3:ℕ) m]; ring

private theorem marks_mono {x M : ℕ → ℕ} {n a b : ℕ}
    (ht : InverseTrace x M n) (hab : a ≤ b) (hb : b ≤ n) : M a ≤ M b := by
  obtain ⟨m,_,hm,_,_⟩ := trace_offset ht a (b-a) (by omega)
  rw [Nat.add_sub_of_le hab] at hm
  omega

/-- Adjacent candidate prefixes can differ by at most 347 binary
    digits beyond the scale contributed by their extra marks. -/
private theorem scale_gap {x M : ℕ → ℕ} {u v d m : ℕ}
    (cu : Cut x M u) (cv : Cut x M v)
    (hv : v = u+d) (hm : M v = M u + m) :
    (2:ℕ)^d ≤ 2^347 * 3^m := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^u)
  calc
    _ = 2^(u+d) := (pow_add _ _ _).symm
    _ ≤ 2^292 * 3^(20410 + M v) := by rw [← hv]; exact cv.lo
    _ = 2^292 * (3^(20410 + M u) * 3^m) := by
      rw [hm, ← Nat.add_assoc 20410, pow_add (3:ℕ) (20410 + M u) m]
    _ ≤ 2^292 * (2^(u+55) * 3^m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ cu.hi)
    _ = 2^u * (2^347 * 3^m) := by
      rw [pow_add (2:ℕ) u 55, show (347:ℕ) = 292+55 by decide, pow_add (2:ℕ) 292 55]
      ac_rfl

-- Split the largest powers into short blocks before doing arithmetic.
private theorem chunk {a b k r s : ℕ} (h : (3:ℕ)^a ≤ 2^b)
    (hr : (3:ℕ)^r < 2^s) : (3:ℕ)^(a*k+r) < 2^(b*k+s) := by
  rw [pow_add, pow_add, pow_mul, pow_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h k))
    (Nat.mul_lt_mul_of_pos_left hr (by positivity))

private theorem first_power : (3:ℕ)^6881 < 2^10907 :=
  chunk (a := 147) (b := 233) (k := 46) (r := 119) (s := 189)
    (by norm_num) (by norm_num)

private theorem second_power : (3:ℕ)^531 < 2^842 :=
  chunk (a := 41) (b := 65) (k := 12) (r := 39) (s := 62)
    (by norm_num) (by norm_num)

private theorem of_power {d m a b : ℕ} (h : (2:ℕ)^d ≤ 2^347 * 3^m)
    (hm : m ≤ a) (hp : (3:ℕ)^a < 2^b) : d < 347 + b := by
  have hh : (2:ℕ)^d < 2^(347+b) := by
    rw [pow_add]
    exact lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left
      (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 3) hm) hp) (by positivity))
  exact lt_of_not_ge fun hge =>
    (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) hge)) hh

/-- The gap first fits inside the full continuation, then its last 1671
    moves, then the block of length 630. -/
theorem block_gap {x M : ℕ → ℕ} {n u v : ℕ} (ht : InverseTrace x M n)
    (cu : Cut x M u) (cv : Cut x M v) (huv : u < v) (hv : v+34743 ≤ n) :
    v-u ≤ 358 ∧ M (v+34743) ≤ M (u+34743)+7 := by
  have hmu := marks_mono ht huv.le (show v ≤ n by omega)
  have hg := scale_gap (d := v-u) (m := M v-M u) cu cv
    (Nat.add_sub_of_le huv.le).symm (Nat.add_sub_of_le hmu).symm
  have h₀ : v-u < 347+10907 :=
    of_power hg ((Nat.sub_le _ _).trans cv.few) first_power
  have h₁ : M v-M u ≤ 531 := by
    have hh := marks_mono ht (a := v) (b := u+34743) (by omega) (by omega)
    rw [cu.total] at hh
    omega
  have h₂ : v-u < 347+842 := of_power hg h₁ second_power
  have h₃ : M v-M u ≤ 9 := by
    have hh := marks_mono ht (a := v+33072) (b := u+34743) (by omega) (by omega)
    rw [cv.before1671, cu.total] at hh
    omega
  have h₄ : v-u < 347+15 := of_power hg h₃ (by norm_num : (3:ℕ)^9 < 2^15)
  have h₅ : M v-M u ≤ 7 := by
    have hh := marks_mono ht (a := v+30631) (b := u+31261) (by omega) (by omega)
    rw [cv.before630, cu.after630] at hh
    omega
  have h₆ : v-u < 347+12 := of_power hg h₅ (by norm_num : (3:ℕ)^7 < 2^12)
  rw [cu.total, cv.total]
  omega

private theorem exclude_pair (hr : NoReturn) {x M : ℕ → ℕ} {n u v : ℕ}
    (ht : InverseTrace x M n) (cu : Cut x M u) (cv : Cut x M v)
    (huv : u < v) (hv : v+34743 ≤ n) : False := by
  obtain ⟨hd,hmarks⟩ := block_gap ht cu cv huv hv
  obtain ⟨m,B,hm,ho,he⟩ := trace_offset ht (u+34743) (v-u) (by omega)
  have hend : u+34743+(v-u) = v+34743 := by omega
  rw [hend] at hm he
  apply hr (v-u) m B (by omega) hd (by omega) ho
  refine (cu.terminal.mul_left (2^(v-u))).symm.trans ?_
  rw [he]
  exact (cv.terminal.mul_left (3^m)).add_left B

/-- A common inverse word admits at most one cut of the specified form. -/
theorem cut_unique (hr : NoReturn) {x M : ℕ → ℕ} {n u v : ℕ}
    (ht : InverseTrace x M n) (cu : Cut x M u) (cv : Cut x M v)
    (hu : u+34743 ≤ n) (hv : v+34743 ≤ n) : u = v := by
  rcases lt_trichotomy u v with h | h | h
  · exact (exclude_pair hr ht cu cv h hv).elim
  · exact h
  · exact (exclude_pair hr ht cv cu h hu).elim

/-! A canonical history is read from the forward shortcut orbit. -/

def shortcut (z : ℕ) : ℕ := if z%2 = 0 then z/2 else (3*z+1)/2

def trajectory (x : ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 => shortcut (trajectory x i)

def back (x n i : ℕ) : ℕ := trajectory x (n-i)

def marks (x n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => marks x n i + back x n (i+1)%2

theorem back_trace (x n : ℕ) : InverseTrace (back x n) (marks x n) n := by
  intro i hi
  have he : back x n i = shortcut (back x n (i+1)) := by
    unfold back
    rw [show n-i = n-(i+1)+1 by omega, trajectory]
  rw [marks]
  by_cases hp : back x n (i+1)%2 = 0
  · left
    rw [shortcut, if_pos hp] at he
    constructor <;> omega
  · right
    rw [shortcut, if_neg hp] at he
    constructor <;> omega

def LargeOdd (x i : ℕ) : Prop :=
  2^14233 ≤ trajectory x i ∧ trajectory x i % 2 = 1

def LastSource (x n : ℕ) : Prop :=
  LargeOdd x n ∧ ∀ j : ℕ, n < j → ¬ LargeOdd x j

theorem last_unique {x n k : ℕ} (hn : LastSource x n) (hk : LastSource x k) : n = k := by
  rcases lt_trichotomy n k with h | h | h
  · exact (hn.2 _ h hk.1).elim
  · exact h
  · exact (hk.2 _ h hn.1).elim

/-- The final point, source time and prefix length determine all three
    pieces of the reversed orbit. The middle piece has length 34743. -/
structure History where
  endpoint : ℕ
  sourceTime : ℕ
  prefixLen : ℕ
  room : prefixLen+34743 ≤ sourceTime
  last : LastSource endpoint sourceTime
  blocks : Cut (back endpoint sourceTime) (marks endpoint sourceTime) prefixLen

theorem endpoint_injective (hr : NoReturn) : Function.Injective History.endpoint := by
  rintro ⟨x,n,u,hu,hn,cu⟩ ⟨y,k,v,hv,hk,cv⟩ hxy
  change x = y at hxy
  subst y
  have hnk := last_unique hn hk
  subst k
  have huv := cut_unique hr (back_trace x n) cu cv hu hv
  subst v
  rfl

#print axioms block_gap
#print axioms cut_unique
#print axioms endpoint_injective

end CollatzDeltaOne.Ridge
