import Zeta7Spine.L1RNG.SeedSpace_uncompiled
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Sort

/-!
E05. One explicit finite grammar for scale-compatible CRT determinant
families. It uses the binary-log cutoff p^2 <= floor(log_2 k), a variant
of the paper's natural-log selector. No analytic or denominator bound is
inferred from this change. The certificate must prove those bounds for
this exact generated family.

All seeds generate finite numerator polynomials and actual pole lists,
not a family of freely assigned polynomial coefficients. The root
and pole predicates use simultaneous congruences, so CRT inversion is
unnecessary. Empty initial pole lists are allowed.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Polynomial

namespace Zeta7Spine.L1RNG

structure ResidueOverride where
  prime : ℕ
  offset : ℕ
  slope : ℕ

structure GeneratorProgram where
  /-- Zero selects the adaptive template count; otherwise a fixed count. -/
  templates : ℕ
  offset : ℕ
  slope : ℕ
  scaleStride : ℕ
  scaleStart : ℕ
  overrides : List ResidueOverride

namespace GeneratorProgram

def decodeOverrides : List ℕ → Option (List ResidueOverride)
  | [] => some []
  | p :: a :: b :: rest => do
      let tail ← decodeOverrides rest
      if 11 < p ∧ Nat.Prime p then
        pure ({ prime := p, offset := a, slope := b } :: tail)
      else none
  | _ => none

/-- Five header naturals followed by (prime, offset, slope) triples.
First matching override wins. Unlisted primes use the default affine rule. -/
def decode (code : List ℕ) : Option GeneratorProgram :=
  match code with
  | m :: a :: b :: step :: start :: rest => do
      let os ← decodeOverrides rest
      pure { templates := m
             offset := a
             slope := b
             scaleStride := step
             scaleStart := start
             overrides := os }
  | _ => none

def filterPrimes (k : ℕ) : List ℕ :=
  (List.range (Nat.log 2 k + 1)).filter (fun p =>
    decide (11 < p ∧ p * p ≤ Nat.log 2 k ∧ Nat.Prime p))

def modulus (k : ℕ) : ℕ :=
  (filterPrimes k).prod

def templateCount (g : GeneratorProgram) (k : ℕ) : ℕ :=
  if g.templates = 0 then
    max 1 (Nat.sqrt (modulus k / (modulus k).totient))
  else g.templates

theorem templateCount_pos (g : GeneratorProgram) (k : ℕ) :
    0 < g.templateCount k := by
  unfold templateCount
  split <;> omega

/-- Distribute exactly 6q multiplicity units across the m templates. -/
def multiplicity (g : GeneratorProgram) (k i : ℕ) : ℕ :=
  let m := g.templateCount k
  let total := 6 * modulus k
  total / m + if i < total % m then 1 else 0

def residue (g : GeneratorProgram) (p i : ℕ) : ℕ :=
  match g.overrides.find? (fun r => r.prime == p) with
  | none => (g.offset + g.slope * i) % p
  | some r => (r.offset + r.slope * i) % p

def «matches» (g : GeneratorProgram) (k i a : ℕ) : Bool :=
  (filterPrimes k).all (fun p => a % p == g.residue p i)

def numeratorRoots (g : GeneratorProgram) (k i : ℕ) : Finset ℕ :=
  (Finset.range (3 * k / 40 + 1)).filter
    (fun a => 0 < a ∧ g.«matches» k i a = true)

def numerator (g : GeneratorProgram) (k : ℕ) : ℚ[X] :=
  ∏ i ∈ Finset.range (g.templateCount k),
    AffineMomentDeterminant.weightPolynomial
      (g.numeratorRoots k i) (g.multiplicity k i)

/-- The selected upper poles satisfy j=0 modulo some filter prime and,
for every template, j=+residue and j=-residue modulo some filter prime.
The prime may differ for the two signs and for each template. -/
def poleAllowed (g : GeneratorProgram) (k j : ℕ) : Bool :=
  let ps := filterPrimes k
  decide (3 * k / 40 < j) &&
    ps.any (fun p => j % p == 0) &&
    (List.range (g.templateCount k)).all (fun i =>
      ps.any (fun p => j % p == g.residue p i) &&
      ps.any (fun p => (j + g.residue p i) % p == 0))

/-- Enumerate zero-based pole indices in range k, then add one. -/
def poleIndices (g : GeneratorProgram) (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun j => g.poleAllowed k (j + 1) = true)

def family (g : GeneratorProgram) : MomentFamily where
  dimension := fun k => (g.poleIndices k).card
  numerator := g.numerator
  poles := fun k i => (g.poleIndices k).orderEmbOfFin rfl i + 1

theorem family_admissible (g : GeneratorProgram) (k : ℕ) :
    g.family.AdmissibleAt k := by
  constructor
  · change (g.poleIndices k).card ≤ k
    simpa [poleIndices] using
      Finset.card_le_card
        (Finset.filter_subset
          (fun j => g.poleAllowed k (j + 1) = true) (Finset.range k))
  · constructor
    · intro i
      change 0 < (g.poleIndices k).orderEmbOfFin rfl i + 1
      omega
    · intro i j hij
      change (g.poleIndices k).orderEmbOfFin rfl i + 1 =
        (g.poleIndices k).orderEmbOfFin rfl j + 1 at hij
      exact ((g.poleIndices k).orderEmbOfFin rfl).injective
        (Nat.add_right_cancel hij)

/-- One explicitly cofinal scale rule, fixed by the finite seed.
The stride is positive by construction. -/
def scales (g : GeneratorProgram) (k : ℕ) : Prop :=
  ∃ n : ℕ, k = (g.scaleStride + 1) * n + g.scaleStart + 1

theorem scales_cofinal (g : GeneratorProgram) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ g.scales k := by
  have h : N ≤ (g.scaleStride + 1) * N := by
    simpa using Nat.mul_le_mul_right N
      (Nat.succ_le_succ (Nat.zero_le g.scaleStride))
  refine ⟨(g.scaleStride + 1) * N + g.scaleStart + 1, ?_, ⟨N, rfl⟩⟩
  omega

end GeneratorProgram
end Zeta7Spine.L1RNG
