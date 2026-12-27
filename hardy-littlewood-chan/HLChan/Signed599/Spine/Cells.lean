import HLChan.Signed599.Spine.Base

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Signed599

/- The vertices are 0, the d prescribed shifts (ending in b), then the
   two ordered lists of free shifts.  Indexing edges by i < j retains
   different edges of the same length in the product of other gaps. -/
def cellGap (xs : List ℕ) (i j : ℕ) : ℕ :=
  (atN xs i - atN xs j) + (atN xs j - atN xs i)

def cellOtherGaps (xs : List ℕ) (i j : ℕ) : ℕ :=
  ∏ v ∈ Finset.range xs.length, ∏ u ∈ Finset.range v,
    if u = i ∧ v = j then 1 else cellGap xs u v

/-- The squarefree part of this gap supported on primes on no other edge. -/
def cellPrivatePart (xs : List ℕ) (i j : ℕ) : ℕ :=
  let g := cellGap xs i j
  let other := cellOtherGaps xs i j
  ∏ p ∈ (Finset.range (g + 1)).filter (fun p =>
      Nat.Prime p ∧ p ∣ g ∧ ¬ p ∣ other), p

/-- New edges include the edges from zero to a free shift. -/
def cellEdgesOK (d B : ℕ) (v : List ℕ) : Prop :=
  let xs := 0 :: v
  ∀ j ∈ Finset.range xs.length, d < j →
    ∀ i ∈ Finset.range j,
      B ^ 9 < cellGap xs i j ^ 10 ∧ B ^ 9 < cellPrivatePart xs i j ^ 10

/- Encode an integral coefficient c by the natural number c+B.
   For k ≥ 1 and B ≥ 1 the permitted magnitudes are at most B. -/
def cellCoefficients (k B : ℕ) : Finset ℕ :=
  (Finset.range (2 * B + 1)).filter (fun t =>
    ((t : ℤ) - (B : ℤ)).natAbs ^ (120 * k) ≤ B)

def cellDot (B : ℕ) (codes v : List ℕ) : ℤ :=
  ∑ j ∈ Finset.range v.length,
    ((atN codes j : ℤ) - (B : ℤ)) * (atN v j : ℤ)

/-- The linear test of (538) with τ = 1/30, using integer powers. -/
def cellLinearOK (k d B : ℕ) (v : List ℕ) : Prop :=
  ∀ codes ∈ words v.length (cellCoefficients k B),
    (∃ j ∈ Finset.range v.length, d ≤ j ∧ atN codes j ≠ B) →
      B ^ 29 < (cellDot B codes v).natAbs ^ 30

def cellPointOK (k d B b : ℕ) (fixed free : List ℕ) : Prop :=
  let v := fixed ++ [b] ++ free
  (∀ a ∈ free, 1 ≤ a ∧ a < b) ∧ v.Nodup ∧
    cellEdgesOK d B v ∧ cellLinearOK k d B v

/-- One offset has probability A_H(v) in (551).  Slot j of a sample
    represents V_(j+1), with the harmless extra V_1 = 0.  Once these
    slots are chosen, at most one value of V_0 can give the sum v. -/
def cellOffsetMass (H R v : ℕ) : ℚ :=
  let len := H - R * (R - 1) / 2
  let draws := (words R (Finset.range R)).filter (fun w =>
    ∀ j ∈ Finset.range R, atN w j ≤ j)
  let hits := draws.filter (fun w =>
    let s := ∑ j ∈ Finset.range R, atN w j
    s ≤ v ∧ v < s + len)
  (hits.card : ℚ) / ((draws.card : ℚ) * (len : ℚ))

def cellPoint (free offsets steps : List ℕ) : List ℕ :=
  (List.range free.length).map fun j =>
    atN free j - atN offsets j + atN steps j

/-- Check the whole cell.  The endpoint check also rules out any
    negative left endpoints before natural subtraction is used. -/
def cellRetained (k d B b H : ℕ) (fixed free offsets : List ℕ) : Prop :=
  (∀ j ∈ Finset.range free.length,
    atN offsets j < atN free j ∧ atN free j - atN offsets j + H ≤ b) ∧
  ∀ steps ∈ words free.length (Finset.range H),
    cellPointOK k d B b fixed (cellPoint free offsets steps)

/-- W of §134.1.  At the given point each origin modulo H corresponds
    to one offset.  Its factor 1/H turns w_H into A_H, independently
    in each free slot.  Admissibility is tested separately in the row. -/
def cellWeight (k d B b : ℕ) (fixed left right : List ℕ) : ℚ :=
  let H := cellWidth k d B
  let R := radius k d B
  let free := left ++ right
  if fixed.length + 1 = d ∧ d < k ∧ left.length = k - d ∧
      right.length = k - d ∧ b ≤ B ∧ (∀ a ∈ fixed, 1 ≤ a ∧ a < b) then
    ∑ offsets ∈ words free.length (Finset.range H),
      if cellRetained k d B b H fixed free offsets then
        ∏ j ∈ Finset.range free.length, cellOffsetMass H R (atN offsets j)
      else 0
  else 0

end MasterPackage.HardyLittlewood.Signed599
