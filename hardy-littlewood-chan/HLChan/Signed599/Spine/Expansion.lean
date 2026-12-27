import HLChan.Signed599.Spine.Base
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Squarefree

/-!
# One side of the signed test in §147

Slots are zero based, in list order. Positions below `d - 1` are prescribed.
Only the local factors depend on the actual gaps. Every prime of the lcm
is used once, including those outside the conductor.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Signed599

def exFree (d : ℕ) (rs : List ℕ) : Finset ℕ :=
  (Finset.range rs.length).filter fun j => d - 1 ≤ j

def exIncidences (rs : List ℕ) (l : ℕ) : Finset ℕ :=
  (Finset.range rs.length).filter fun j => l ∣ atN rs j

/-- Zero is the sentinel for an empty set of primes. -/
def exLeast (s : Finset ℕ) : ℕ :=
  if hs : s.Nonempty then s.min' hs else 0

/-- Equation (553). A prescribed slot is always included in the fixed lcm. -/
def exKeep553 (k d B f : ℕ) (rs : List ℕ) : Prop :=
  let fixedMods := (List.range rs.length).map fun j =>
    if j ∈ exFree d rs ∧ smallProduct k * atN rs j ≤ radius k d B then 1
    else atN rs j
  f ∣ smallProduct k * lcmList fixedMods

/-- The shared part s_j, using squarefreeness of the input moduli. -/
def exShared (rs : List ℕ) (j : ℕ) : ℕ :=
  ∏ l ∈ (atN rs j).primeFactors.filter (fun l =>
    2 ≤ (exIncidences rs l).card), l

def exPrivate (k : ℕ) (rs : List ℕ) (j : ℕ) : Finset ℕ :=
  (atN rs j).primeFactors.filter fun l =>
    k < l ∧ (exIncidences rs l).card = 1

/-- The least private conductor prime above k at a free slot, or zero. -/
def exReserved (k d f : ℕ) (rs : List ℕ) (j : ℕ) : ℕ :=
  if j ∈ exFree d rs then exLeast ((exPrivate k rs j).filter fun l => l ∣ f)
  else 0

/-- Exactly the primes at which (554) is applied. -/
def exSplit (k d f : ℕ) (rs : List ℕ) : Finset ℕ :=
  (lcmList rs).primeFactors.filter fun l =>
    ∃ j ∈ exFree d rs, l ∈ exPrivate k rs j ∧
      exReserved k d f rs j ≠ 0 ∧ l ≠ exReserved k d f rs j

/-- I is the set of primes at which the branch chose an indicator. -/
def exIndicatorProduct (rs : List ℕ) (I : Finset ℕ) (j : ℕ) : ℕ :=
  ∏ l ∈ I.filter (fun l => l ∣ atN rs j), l

/-- The period m_j from §140, before taking the lcm with Q. -/
def exPeriod (k d f : ℕ) (rs : List ℕ) (I : Finset ℕ) (j : ℕ) : ℕ :=
  let r := exReserved k d f rs j
  if r = 0 then atN rs j
  else exShared rs j * r * exIndicatorProduct rs I j

def exKeep555 (k d B f : ℕ) (rs : List ℕ) (I : Finset ℕ) : Prop :=
  ∀ j ∈ exFree d rs, exReserved k d f rs j ≠ 0 →
    radius k d B < smallProduct k * exPeriod k d f rs I j

/-- On units modulo a prime the inverse is the unique such residue. -/
def exInverse (l u : ℕ) : ℕ :=
  exLeast ((Finset.range l).filter fun v => (u * v) % l = 1)

/-- An integer lift of A_l. Divisibility tests below reduce the sum modulo l. -/
def exPhase (l : ℕ) (slots : Finset ℕ) (H : ℕ → ℕ) (a : ℕ → ℤ) : ℤ :=
  ∑ j ∈ slots, if l ∣ H j then a j * (exInverse l (H j / l) : ℤ) else 0

/-- Both local implications of (597) for one common frequency vector.
The exponent ten clears the fixed choice δ = 1/10 in §138. -/
def exPhaseConditions (k d B f : ℕ) (rs : List ℕ) (splitPrimes : Finset ℕ)
    (H : ℕ → ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ l ∈ (lcmList rs).primeFactors, k < l →
    exIncidences rs l ⊆ exFree d rs →
      let A := exPhase l (exFree d rs) H a
      (l ∣ f → l ∉ splitPrimes → ¬ (l : ℤ) ∣ A) ∧
      (B < l ^ 10 → ¬ l ∣ smallProduct k * f →
        2 ≤ (exIncidences rs l).card → (l : ℤ) ∣ A)

/-- Equation (597). Each H'_j divides Q times the original lcm. Reducing
each a_j to a centered representative modulo H'_j preserves all phase tests
and can only decrease its square. Thus the finite common bound suffices.
The existence test does not count the witnesses. -/
def exKeep597 (k d X B f : ℕ) (rs : List ℕ) (splitPrimes I : Finset ℕ) : Prop :=
  let H := fun j => Nat.lcm (smallProduct k) (exPeriod k d f rs I j)
  let bound := smallProduct k * lcmList rs
  ∃ v ∈ words rs.length (Finset.range (2 * bound + 1)),
    let a := fun j => (atN v j : ℤ) - (bound : ℤ)
    (∀ j ∈ exFree d rs,
      (2 * (k : ℤ) * a j) ^ 2 * (radius k d B : ℤ) ^ 3 ≤
        ((bitScale X : ℤ) * (H j : ℤ)) ^ 2) ∧
    exPhaseConditions k d B f rs splitPrimes H a

/-- Local pieces of (554). The match piece occurs only at conductor primes. -/
def exConstant (l f : ℕ) : ℚ := if l ∣ f then -1 else 1

def exZero (l f h : ℕ) : ℚ :=
  if h % l = 0 then (if l ∣ f then 1 else -1) else 0

def exMatch (l p h : ℕ) : ℚ :=
  if p % l = h % l then (l : ℚ) - 1 else 0

/-- At an exterior prime this is only the unit test. -/
def exIntact (l f p h : ℕ) : ℚ :=
  if h % l = 0 then 0 else if l ∣ f then exMatch l p h - 1 else 1

theorem exLocal554 (l f p h : ℕ) (hp : p % l ≠ 0) :
    exConstant l f + exZero l f h + (if l ∣ f then exMatch l p h else 0) =
      exIntact l f p h := by
  by_cases hf : l ∣ f
  · by_cases hh : h % l = 0
    · simp [exConstant, exZero, exMatch, exIntact, hf, hh, hp]
    · simp [exConstant, exZero, exIntact, hf, hh, sub_eq_add_neg, add_comm]
  · by_cases hh : h % l = 0 <;> simp [exConstant, exZero, exIntact, hf, hh]

/-- I selects an indicator rather than the constant. P selects the
p-congruence among those indicators. The remaining indicators test h = 0
modulo l. Expanded primes are private and receive no extra unit test. -/
def exFactor (b p f : ℕ) (xs rs : List ℕ) (splitPrimes I P : Finset ℕ) (l : ℕ) : ℚ :=
  let J := exIncidences rs l
  let h := b - atN xs (exLeast J)
  if l ∈ splitPrimes then
    if l ∈ I then (if l ∈ P then exMatch l p h else exZero l f h)
    else exConstant l f
  else if ∀ i ∈ J, (b - atN xs i) % l = h % l then exIntact l f p h
  else 0

/-- The surviving expanded kernel on one side. The caller supplies
the outer cuts, anchor units, weights and totient denominator. P varies
only over conductor primes in I, so each local choice occurs once. -/
def exKernelWith (use597 : Bool) (k d X B b p f : ℕ) (xs rs : List ℕ) : ℚ :=
  let E := exSplit k d f rs
  if exKeep553 k d B f rs then
    ∑ I ∈ E.powerset,
      if exKeep555 k d B f rs I ∧
          (use597 = false ∨ exKeep597 k d X B f rs E I) then
        ∑ P ∈ (I.filter fun l => l ∣ f).powerset,
          ∏ l ∈ (lcmList rs).primeFactors, exFactor b p f xs rs E I P l
      else 0
  else 0

def expandedKernel565 (k d X B b p f : ℕ) (xs rs : List ℕ) : ℚ :=
  exKernelWith false k d X B b p f xs rs

def expandedKernel (k d X B b p f : ℕ) (xs rs : List ℕ) : ℚ :=
  exKernelWith true k d X B b p f xs rs

end MasterPackage.HardyLittlewood.Signed599
end
