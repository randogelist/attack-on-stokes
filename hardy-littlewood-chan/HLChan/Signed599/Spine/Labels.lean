import HLChan.Signed599.Spine.Base
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Order.Interval.Finset.Nat

/-! Ordered labels, scalar weights and the two pair restrictions of §129.1. -/

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Signed599

/-- In §96.1, η = k² / labelEtaDen and ν = 1 / (i+1). -/
def labelEtaDen (i k : ℕ) : ℕ := k ^ 2 * (i + 1) + 1

/-- Numerator of ρ = (7ν + η)/8 in §100.3. -/
def labelRhoNum (i k : ℕ) : ℕ :=
  7 * labelEtaDen i k + k ^ 2 * (i + 1)

def labelRhoDen (i k : ℕ) : ℕ := 8 * (i + 1) * labelEtaDen i k

/-- Strict survival of rule A (380) with w = 1. By §99.1 the full
smooth choice simultaneously minimizes all factors. The conductor f
is squarefree since it divides the lcm of the squarefree entries. -/
def labelRuleA (i k X B : ℕ) (rs : List ℕ) (f : ℕ) : Prop :=
  let y := (bitScale X) ^ 2
  let smooth := ∏ p ∈ f.primeFactors.filter (fun p => p ≤ y), p
  let C : ℕ := 4 * (2 * y) ^ (2 * (k - 1))
  let A : ℚ := ∏ j ∈ Finset.range rs.length,
    let v := Nat.gcd (atN rs j) f
    let e := Nat.gcd v smooth
    max (1 : ℚ) ((v : ℚ) ^ 2 / ((B : ℚ) * (e : ℚ)))
  (C : ℚ) ^ labelEtaDen i k * (X : ℚ) ^ (k ^ 2) < A ^ labelEtaDen i k

/-- The §86.1 expansion of the high conductor part of (353).
The local kernel handles compatibility with the actual shifts. -/
def labels (i k X B b : ℕ) : Finset (List ℕ × ℕ × ℕ) :=
  let mods := (Finset.Icc 1 (2 * X)).filter fun r => Squarefree r
  (words (k - 1) mods).biUnion fun rs =>
    let q := lcmList rs
    let fs := q.divisors.filter fun f => Nat.sqrt B < f ∧ labelRuleA i k X B rs f
    let ps := (Finset.Ioc b (b + X)).filter fun p => Nat.Prime p ∧ ¬ p ∣ q
    fs.biUnion fun f => ps.image fun p => (rs, f, p)

/-- The quotient b_t(m)/t in §83.1. -/
def labelBits (t m : ℕ) : ℚ := (Nat.log 2 (m ^ t) : ℚ) / (t : ℚ)

/-- The scalar part of (353) for one conductor, excluding the local kernel.
The product counts each position, including repeated moduli. -/
def labelWeight (t : ℕ) (u : List ℕ × ℕ × ℕ) : ℚ :=
  let rs := u.1
  let p := u.2.2
  let w : ℚ := ∏ j ∈ Finset.range rs.length,
    let r := atN rs j
    (-((ArithmeticFunction.moebius r : ℤ) : ℚ)) * labelBits t r
  labelBits t p / (Nat.sqrt p : ℚ) * w / (Nat.totient (lcmList rs) : ℚ)

/-- The two competing bounds in (420), with the multiplicity R divided
out once in the second bound. -/
def labelL (X B : ℕ) (u : List ℕ × ℕ × ℕ) : ℚ :=
  let f := u.2.1
  let v := fun j : ℕ => Nat.gcd (atN u.1 j) f
  let R : ℚ := (∏ j ∈ Finset.range u.1.length, (v j : ℚ)) / (f : ℚ)
  let M : ℚ := ∏ j ∈ Finset.range u.1.length, max (1 : ℚ) ((v j : ℚ) / (B : ℚ))
  min (1 + (X : ℚ) / (f : ℚ))
    (max (1 : ℚ) ((X : ℚ) / (f : ℚ) ^ 2) * M / R)

def labelDist (x y : ℕ) : ℕ := (x - y) + (y - x)

/-- Complement of the weak deletion inequality (423). -/
def labelKeep423 (i k X B : ℕ) (u v : List ℕ × ℕ × ℕ) : Prop :=
  let f := u.2.1
  let g := v.2.1
  let H := 1 + labelDist f g
  let W := min ((H : ℚ) ^ 2) ((f : ℚ) * (g : ℚ) / (Nat.gcd f g : ℚ) ^ 2)
  (X : ℚ) ^ (2 * labelRhoNum i k) <
    (W * labelL X B u * labelL X B v) ^ labelRhoDen i k

/-- Q from (350). The translated maximum contributes the anchor p. -/
def labelRad (b : ℕ) (xs : List ℕ) (u : List ℕ × ℕ × ℕ) : ℕ :=
  let p := u.2.2
  let N := lcmList u.1 * p * (∏ j ∈ Finset.range xs.length, (p - b + atN xs j))
  ∏ r ∈ N.primeFactors, r

/-- In (531), |p' - p - (x - y)| is the natural distance between
p' + y and p + x. Both patterns include the shared maximum b. -/
def labelKeep531 (i k X b : ℕ) (xs ys : List ℕ)
    (u v : List ℕ × ℕ × ℕ) : Prop :=
  let p := u.2.2
  let p' := v.2.2
  let G := Nat.gcd (labelRad b xs u) (labelRad b ys v)
  let d := labelRhoDen i k
  let T := X ^ labelRhoNum i k * G ^ d
  T ^ 2 < (p * p') ^ d ∧
    ∀ x ∈ (b :: xs), ∀ y ∈ (b :: ys), T < (1 + labelDist (p' + y) (p + x)) ^ d

/-- The two label pair masks in §129.1. Rule B is absent. -/
def pairOK (i k X B b : ℕ) (xs ys : List ℕ)
    (u v : List ℕ × ℕ × ℕ) : Prop :=
  labelKeep423 i k X B u v ∧ labelKeep531 i k X b xs ys u v

end MasterPackage.HardyLittlewood.Signed599
