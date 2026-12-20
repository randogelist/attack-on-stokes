import CX_this

/-!
The full score of §04. Each term has its own search over precisions
1, 2, 4, … . The definition uses rational comparisons throughout.
The zero fallback makes the search total. Ruling out this fallback
on admissible inputs requires a convergence proof.
-/

namespace QQRHPrimeRootArithmetic.PartB

noncomputable section

def widths (m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter fun h =>
    0 < h ∧ 4 * m ≤ h ^ 2 ∧ 4 * h ≤ m

def scale (m : ℕ) : ℕ := 2 ^ (4 * m ^ 2 + 6)

theorem scale_pos (m : ℕ) : 0 < scale m := by
  unfold scale
  positivity

def fullPrimes (m : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (4 * m ^ 2) + 1)).filter Nat.Prime

def timeParam (h : ℕ) : ℚ := (h : ℚ) ^ 2 / 4 + 1 / 8

def centerParam (m h : ℕ) (b : Bool) : ℚ :=
  (m : ℚ) ^ 2 + if b then (h : ℚ) / (2 * (m : ℚ)) else 0

namespace Enclosure

structure Bounds where
  lo : ℚ
  hi : ℚ

def point (x : ℚ) : Bounds := ⟨x, x⟩

def add (a b : Bounds) : Bounds := ⟨a.lo + b.lo, a.hi + b.hi⟩

def neg (a : Bounds) : Bounds := ⟨-a.hi, -a.lo⟩

def sub (a b : Bounds) : Bounds := add a (neg b)

def mul (a b : Bounds) : Bounds :=
  let w := a.lo * b.lo
  let x := a.lo * b.hi
  let y := a.hi * b.lo
  let z := a.hi * b.hi
  ⟨min (min w x) (min y z), max (max w x) (max y z)⟩

def square (a : Bounds) : Bounds :=
  let x := a.lo ^ 2
  let y := a.hi ^ 2
  ⟨if a.lo ≤ 0 ∧ 0 ≤ a.hi then 0 else min x y, max x y⟩

def divide (a b : Bounds) : Option Bounds :=
  if 0 < b.lo then some (mul a ⟨1 / b.hi, 1 / b.lo⟩) else none

/-- Used for prime arguments p ≥ 2. -/
def logBounds (l p : ℕ) : Bounds :=
  let z := ((p : ℚ) - 1) / ((p : ℚ) + 1)
  let a := 2 * ∑ i ∈ Finset.range l, z ^ (2 * i + 1) / (2 * (i : ℚ) + 1)
  let r := 2 * z ^ (2 * l + 1) / ((2 * (l : ℚ) + 1) * (1 - z ^ 2))
  ⟨a, a + r⟩

def atanPartial (l : ℕ) (x : ℚ) : ℚ :=
  ∑ i ∈ Finset.range l,
    (-1 : ℚ) ^ i * x ^ (2 * i + 1) / (2 * (i : ℚ) + 1)

def atanBounds (l : ℕ) (x : ℚ) : Bounds :=
  let a := atanPartial l x
  let b := atanPartial (l + 1) x
  ⟨min a b, max a b⟩

def piBounds (l : ℕ) : Bounds :=
  sub (mul (point 16) (atanBounds l (1 / 5)))
      (mul (point 4) (atanBounds l (1 / 239)))

def expNonneg (l : ℕ) (x : ℚ) : Option Bounds :=
  if x < (l : ℚ) + 1 then
    let a := ∑ i ∈ Finset.range l, x ^ i / (Nat.factorial i : ℚ)
    let r := (x ^ l / (Nat.factorial l : ℚ)) / (1 - x / ((l : ℚ) + 1))
    some ⟨a, a + r⟩
  else none

def expPoint (l : ℕ) (x : ℚ) : Option Bounds := do
  if x < 0 then
    let a ← expNonneg l (-x)
    divide (point 1) a
  else
    expNonneg l x

def expBounds (l : ℕ) (a : Bounds) : Option Bounds := do
  let lower ← expPoint l a.lo
  let upper ← expPoint l a.hi
  some ⟨lower.lo, upper.hi⟩

def sqrtPoint (x : ℚ) : ℕ → Bounds
  | 0 => ⟨0, max 1 x⟩
  | l + 1 =>
    let a := sqrtPoint x l
    let c := (a.lo + a.hi) / 2
    if c ^ 2 = x then point c
    else if c ^ 2 < x then ⟨c, a.hi⟩ else ⟨a.lo, c⟩

def sqrtBounds (l : ℕ) (a : Bounds) : Option Bounds :=
  if 0 ≤ a.lo then
    some ⟨(sqrtPoint a.lo l).lo, (sqrtPoint a.hi l).hi⟩
  else none

def mainTerm (t y : ℚ) (l : ℕ) : Option Bounds :=
  expPoint l (y / 2 + t / 4)

def primeTerm (t y : ℚ) (p l : ℕ) : Option Bounds := do
  let a := logBounds l p
  let exponent ← divide (neg (square (sub a (point y)))) (point (4 * t))
  let gaussian ← expBounds l exponent
  let radicand := mul (mul (mul (point 4) (piBounds l)) (point t)) (point (p : ℚ))
  let denominator ← sqrtBounds l radicand
  divide (mul a gaussian) denominator

/-- Index j denotes precision 2^j. A failed operation or excessive width
    causes this trial to return none. -/
def trial (s : ℕ) (f : ℕ → Option Bounds) (j : ℕ) : Option ℤ := do
  let a ← f (2 ^ j)
  if a.hi - a.lo ≤ 1 / (s : ℚ) then
    some ⌊(s : ℚ) * (a.lo + a.hi) / 2 + 1 / 2⌋
  else none

abbrev succeeds (s : ℕ) (f : ℕ → Option Bounds) : Prop :=
  ∃ j : ℕ, (trial s f j).isSome = true

open Classical in
def rounded (s : ℕ) (f : ℕ → Option Bounds) : ℤ :=
  if h : succeeds s f then (trial s f (Nat.find h)).getD 0 else 0

theorem rounded_first (s : ℕ) (f : ℕ → Option Bounds) (h : succeeds s f) :
    ∃ j : ℕ, trial s f j = some (rounded s f) ∧ ∀ i < j, trial s f i = none := by
  classical
  unfold succeeds at h
  refine ⟨Nat.find h, ?_, ?_⟩
  · have hs := Nat.find_spec h
    unfold rounded
    rw [dif_pos h]
    cases he : trial s f (Nat.find h) with
    | none => simp [he] at hs
    | some z => rfl
  · intro i hi
    have hn := Nat.find_min h hi
    cases he : trial s f i with
    | none => rfl
    | some z => simp [he] at hn

end Enclosure

/-- Signed integer Z for any finite prime set. The flags false and true
    respectively select the shifts 0 and h/(2m). -/
def sampleOn (V : Finset ℕ) (m h : ℕ) (b : Bool) : ℤ :=
  let t := timeParam h
  let y := centerParam m h b
  let s := scale m
  Enclosure.rounded s (Enclosure.mainTerm t y) - (s : ℤ) / 2 -
    ∑ p ∈ V, Enclosure.rounded s (Enclosure.primeTerm t y p)

def sample (m h : ℕ) (b : Bool) : ℤ :=
  sampleOn (fullPrimes m) m h b

def amplitude (m h : ℕ) : ℕ :=
  max (scale m) (max (sample m h false).natAbs (sample m h true).natAbs)

/-- L(u/s), with the denominator cleared and the binary length of u
    included in the search. Finset.sup returns zero on the empty set. -/
def thresholdIndex (s u : ℕ) : ℕ :=
  ((Finset.range (Nat.log2 u + 2)).filter fun k =>
    0 < k ∧ s * (k + 1) ^ (k * (k + 1)) ≤ u * k ^ (k * (k + 1))).sup id

def score (m : ℕ) : ℕ :=
  if m < 1024 then 0
  else (widths m).sup fun h => h ^ 2 * thresholdIndex (scale m) (amplitude m h)

theorem thresholdIndex_self (s : ℕ) (hs : 0 < s) : thresholdIndex s s = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold thresholdIndex
  apply Finset.sup_le
  intro k hk
  obtain ⟨_, hkpos, hbad⟩ := Finset.mem_filter.mp hk
  have he : k * (k + 1) ≠ 0 := by positivity
  have hp := Nat.pow_lt_pow_left (Nat.lt_succ_self k) he
  exact False.elim ((not_lt_of_ge hbad) (Nat.mul_lt_mul_of_pos_left hp hs))

theorem score_eq_zero (m : ℕ)
    (hsmall : ∀ h ∈ widths m, ∀ b : Bool, (sample m h b).natAbs ≤ scale m) :
    score m = 0 := by
  unfold score
  split
  · rfl
  · apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro h hh
    have ha : amplitude m h = scale m :=
      max_eq_left (max_le (hsmall h hh false) (hsmall h hh true))
    apply le_of_eq
    rw [ha, thresholdIndex_self _ (scale_pos m), Nat.mul_zero]

end

end QQRHPrimeRootArithmetic.PartB
