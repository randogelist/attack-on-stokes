import CollatzFastShell.Spine.Mass

/-! A closed integer specification of the BX43 search result.
No reduction of the full table is requested during elaboration. -/
namespace CollatzFastShell

set_option autoImplicit false

namespace Recipe

/-- All base rows are indexed by d·3^12+r. A legal x has x = 3r+2
modulo 3^13, so division by three followed by reduction recovers r. -/
def lookup (a : Array ℕ) (d x : ℕ) : ℕ :=
  (a[d * 531441 + (x / 3) % 531441]?).getD 0

/-- Evaluate the three actual parent lifts separately. Their even term
is common, and the least support agrees with the optimized search. -/
def cell (a : Array ℕ) (i : Fin 17537553) : ℕ :=
  let d := i.val / 531441
  let x := 3 * (i.val % 531441) + 2
  let u := RowTable.support false (lookup a) d
  min (u x) (min (u (x + 1594323)) (u (x + 3188646))) / RowTable.D

def makeRound (a : Array ℕ) : Array ℕ := Array.ofFn (cell a)

def rounds : ℕ → Array ℕ
  | 0 => Array.replicate 17537553 10000000
  | j+1 => makeRound (rounds j)

/-- Rounded upper bounds from (77). Validity checks the powers again. -/
def capAt (d : Fin 33) : ℕ :=
  if d.val = 0 then 2328885
  else if d.val ≤ 2 then 4197818
  else if d.val ≤ 4 then 7566571
  else if d.val ≤ 6 then 13638752
  else if d.val ≤ 8 then 24583864
  else if d.val ≤ 10 then 44312438
  else if d.val ≤ 12 then 79873210
  else RowTable.H

def tableOf (a : Array ℕ) : RowTable where
  h d r := (a[d.val * 531441 + r.val]?).getD 0
  cap := capAt

end Recipe

def canonical : RowTable := Recipe.tableOf (Recipe.rounds 99)

/-- The only argument concerns a fixed, finite, decidable integer calculation. -/
def canonicalCertificate (h : canonical.Valid) : FiniteCertificate := ⟨canonical, h⟩

end CollatzFastShell
