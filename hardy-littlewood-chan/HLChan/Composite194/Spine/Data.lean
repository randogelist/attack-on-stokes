import HLChan.Composite194.Spine.Cutoff
import HLChan.Composite194.Spine.Kernel

/-!
Revision 8, §§40, 43 and 50. A gap set contains the positive gaps only.
Representatives are indexed from 0, so that the corresponding anchor is
1 + j*t. All searches are over finite sets.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Composite194

def bitWeight (t v : ℕ) : ℤ := (Nat.log 2 (v ^ t) : ℕ)
def mob (d : ℕ) : ℤ := ArithmeticFunction.moebius d
def magnitude (k t : ℕ) : ℕ := t * (2 * t ^ 2) ^ (k - 1)
def blockStart (f : ℕ) : ℕ := 2 ^ Nat.log 2 f

def primorial (z : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, p

def smallMask (t : ℕ) : ℕ :=
  let Z := (Finset.Icc 1 (Nat.log 2 (t ^ 2))).filter
    (fun z => primorial z ^ 9 ≤ (t ^ 2) ^ 2)
  primorial (Z.sup id)

def gapRadical (h : Finset ℕ) : ℕ :=
  ∏ p ∈ h.biUnion (fun i => i.primeFactors), p

def upperMask (k t : ℕ) (h : Finset ℕ) : ℕ :=
  if k = 2 then Nat.lcm (gapRadical h) (smallMask t) else gapRadical h

def diameter (h : Finset ℕ) : ℕ := h.sup id

def gapAdmissible (k : ℕ) (h : Finset ℕ) : Prop :=
  ∀ p ∈ Finset.Icc 2 k, Nat.Prime p →
    ((insert 0 h).image (fun i => i % p)).card < p

def reflectGap (t B : ℕ) (h : Finset ℕ) : Prop :=
  B ≤ t ∧ ∀ i ∈ insert 0 h, diameter h - i ∈ insert 0 h

def wide (k t B : ℕ) : Prop := k = 2 ∧ t ^ 2 ≤ 4 * B

def anchors (t a : ℕ) : Finset ℕ :=
  (Finset.Ioc (a + t) (t ^ 2 + a)).filter (fun m => 2 ≤ m.primeFactors.card)

theorem anchor_support {m t a : ℕ} (hm : m ∈ anchors t a) :
    a + t < m ∧ m ≤ t ^ 2 + a ∧ 2 ≤ m.primeFactors.card := by
  obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hm
  exact ⟨(Finset.mem_Ioc.mp hi).1, (Finset.mem_Ioc.mp hi).2, hp⟩

theorem anchor_not_prime {m t a : ℕ} (hm : m ∈ anchors t a) : ¬ m.Prime := by
  intro hp
  have hc := (anchor_support hm).2.2
  rw [hp.primeFactors, Finset.card_singleton] at hc
  omega

def leastOf (s : Finset ℕ) : ℕ := if hs : s.Nonempty then s.min' hs else 1

def twoPrimes (m : ℕ) : ℕ :=
  let p := leastOf m.primeFactors
  p * leastOf (m.primeFactors.erase p)

/-- Equation (192). Use the two least distinct prime divisors. -/
def headDivisors (t f m : ℕ) : Finset ℕ :=
  let C := headCut t (blockStart f)
  let pq := twoPrimes m
  m.divisors.filter fun d =>
    let d₀ := d / Nat.gcd d pq
    Squarefree d ∧ d ≤ C ∧ d₀ ≤ C ∧ C < pq * d₀

def headWeight (t f m : ℕ) : ℤ :=
  ∑ d ∈ headDivisors t f m, mob d * bitWeight t (m / d)

theorem head_straddles {t f m d : ℕ} (hd : d ∈ headDivisors t f m) :
    d ∣ m ∧ Squarefree d ∧ d ≤ headCut t (blockStart f) ∧
    headCut t (blockStart f) < twoPrimes m * (d / Nat.gcd d (twoPrimes m)) := by
  obtain ⟨hmem, hs, hle, _, hlt⟩ := Finset.mem_filter.mp hd
  exact ⟨(Nat.mem_divisors.mp hmem).1, hs, hle, hlt⟩

/-- Each gap labels its own divisor coordinate. -/
abbrev Vec (h : Finset ℕ) (t : ℕ) := ↥h → Fin (2 * t ^ 2 + 1)

variable {h : Finset ℕ} {t : ℕ}

def divisorVectors (h : Finset ℕ) (t a : ℕ) : Finset (Vec h t) :=
  Finset.univ.filter fun r : Vec h t => ∀ i : ↥h,
    1 ≤ (r i).val ∧ (r i).val ≤ t ^ 2 + a + i.val ∧ Squarefree (r i).val

def supportAt (r : Vec h t) (p : ℕ) : Finset ↥h :=
  Finset.univ.filter fun i => p ∣ (r i).val

def primesOf (r : Vec h t) : Finset ℕ :=
  (Finset.univ : Finset ↥h).biUnion fun i => (r i).val.primeFactors

/-- All coordinates are squarefree, so this product is the lcm. -/
def modulus (r : Vec h t) : ℕ := ∏ p ∈ primesOf r, p

/-- Enumerate compatible residues in [0,q), including the class 0 at q=1.
There is no unit filter in case A. -/
def residues (r : Vec h t) : Finset ℕ :=
  (Finset.range (modulus r)).filter fun c =>
    ∀ i : ↥h, (r i).val ∣ c + i.val

def vectorWeight (r : Vec h t) : ℤ :=
  ∏ i : ↥h, -(mob (r i).val) * bitWeight t (r i).val

def shared (r : Vec h t) : Finset ℕ :=
  (primesOf r).filter fun p => 2 ≤ (supportAt r p).card

def sharedProduct (r : Vec h t) : ℕ := ∏ p ∈ shared r, p

/-- All possible rankings with distinct ranks give all coordinate orders. -/
def laterProduct (r : Vec h t) (rank : ↥h → Fin h.card) (i : ↥h) : ℕ :=
  ∏ p ∈ (shared r).filter (fun p =>
    i ∈ supportAt r p ∧ ∃ j ∈ supportAt r p, rank j < rank i), p

def incidenceDrop (B : ℕ) (r : Vec h t) : Prop :=
  sharedProduct r ^ 2 ≥ t ^ 2 ∨
    ∃ rank : ↥h → Fin h.card, Function.Injective rank ∧
      t ^ 2 ≤ sharedProduct r * ∏ i : ↥h, min B (laterProduct r rank i)

/-- The existential is a filter, so a conductor is counted at most once. -/
def assignable (B : ℕ) (r : Vec h t) (f : ℕ) : Prop :=
  ∃ owner : ↥(f.primeFactors) → ↥h,
    (∀ p, owner p ∈ supportAt r p.val) ∧
    ∀ i : ↥h,
      let q := f.primeFactors.attach.filter fun p => owner p = i
      (∏ p ∈ q, p.val) ^ 2 ≤ B *
        ∏ p ∈ q.filter (fun p => p.val ∈ shared r), p.val

end MasterPackage.HardyLittlewood.Composite194
