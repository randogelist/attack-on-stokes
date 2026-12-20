import Zeta7Spine.L1RNG.FiniteSeedDecoder_uncompiled
import Zeta7Spine.L1RNG.CRTGenerator_uncompiled
import Zeta7Spine.L1RNG.SignedWitness_uncompiled

/-!
B05. Freeze a concrete finite-code registry and attach proofs to the
exact generated family. This first language is intentionally restricted:
it does not enumerate every possible CRT family or rank estimate.

The finite geometry and routing obligations are supplied by construction.
The actual arithmetic and analytic proof obligations are not decided by
the parser and are not assumed as global axioms. No search is run.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Zeta7Spine.L1RNG
namespace ConcreteRegistry

/-- An integer-valued upper-bound expression a+ceil(b*k/(d*p^e)).
The stored denominator parameter is d-1, so division is always defined. -/
structure GrowthRule where
  constant : ℕ
  linear : ℕ
  divisorMinusOne : ℕ
  primeExponent : ℕ

def GrowthRule.value (r : GrowthRule) (k p : ℕ) : ℕ :=
  let d := (r.divisorMinusOne + 1) * (max p 1) ^ r.primeExponent
  r.constant + (r.linear * k + d - 1) / d

/-- Tag zero is the exceptional bucket. Tag i+1 is regular cell i.
A rule contributes one depth/rank pair; its validity as a matrix
decomposition bound must be proved separately. -/
structure RankRule where
  tag : ℕ
  depth : GrowthRule
  rank : GrowthRule

def decodeRankRules : List ℕ → Option (List RankRule)
  | [] => some []
  | t :: a :: b :: c :: e :: f :: g :: h :: j :: rest => do
      let tail ← decodeRankRules rest
      pure ({ tag := t
              depth := { constant := a, linear := b, divisorMinusOne := c, primeExponent := e }
              rank := { constant := f, linear := g, divisorMinusOne := h, primeExponent := j } } :: tail)
  | _ => none

def inCell (P : RationalProfile) (i : P.Index) (x : ℚ) : Prop :=
  (P.cell i).left < x ∧ x ≤ (P.cell i).right

instance (P : RationalProfile) (i : P.Index) (x : ℚ) :
    Decidable (inCell P i x) := by
  unfold inCell
  infer_instance

/-- Search the finite index list in order. A missing cell is exceptional;
no cost is dropped. -/
def firstCell (P : RationalProfile) (x : ℚ) :
    List P.Index → Option P.Index
  | [] => none
  | i :: rest => if inCell P i x then some i else firstCell P x rest

theorem firstCell_sound (P : RationalProfile) (x : ℚ)
    (indices : List P.Index) (i : P.Index)
    (h : firstCell P x indices = some i) : inCell P i x := by
  induction indices with
  | nil => simp [firstCell] at h
  | cons j rest ih =>
    by_cases hj : inCell P j x
    · have hji : j = i := by
        simpa [firstCell, hj] using h
      simpa only [← hji] using hj
    · apply ih
      simpa [firstCell, hj] using h

/-- Fixed exceptional policy for this version: all filter primes, primes
at most seven, and the low nonfilter range. The policy does not prove a
small exceptional budget; that budget remains a certificate obligation. -/
def exceptional (k p : ℕ) : Bool :=
  decide (p ≤ 7) ||
    (GeneratorProgram.filterPrimes k).contains p ||
    decide (p ≤ k / (GeneratorProgram.modulus k * (Nat.log 2 k + 1)^2))

def bucket (s : Seed) (k p : ℕ) : Option s.profile.Index :=
  if exceptional k p = true then none
  else firstCell s.profile ((p : ℚ) / (k : ℚ)) (List.finRange s.profile.cells.length)

theorem bucket_inside (s : Seed) (k p : ℕ) (i : s.profile.Index)
    (h : bucket s k p = some i) :
    (s.profile.cell i).left < (p : ℚ) / (k : ℚ) ∧
      (p : ℚ) / (k : ℚ) ≤ (s.profile.cell i).right := by
  by_cases he : exceptional k p = true
  · simp [bucket, he] at h
  · apply firstCell_sound s.profile ((p : ℚ) / (k : ℚ))
      (List.finRange s.profile.cells.length) i
    simpa [bucket, he] using h

def tagNumber {s : Seed} (tag : Option s.profile.Index) : ℕ :=
  match tag with
  | none => 0
  | some i => i.val + 1

structure Program where
  generator : GeneratorProgram
  rules : List RankRule

/-- Reject malformed generators, rank rules with invalid bucket tags,
and malformed rational profiles before fixing the interpretation. -/
def parse (s : Seed) : Option Program :=
  if FiniteSeedDecoder.shapeGate s = true then do
    let g ← GeneratorProgram.decode s.generatorCode
    let rs ← decodeRankRules s.rankRuleCode
    if rs.all (fun r => decide (r.tag ≤ s.profile.cells.length)) then
      pure { generator := g, rules := rs }
    else none
  else none

theorem parse_shape (s : Seed) (P : Program) (h : parse s = some P) :
    s.profile.Valid ∧ 0 ≤ s.exceptionalBudget := by
  by_cases hg : FiniteSeedDecoder.shapeGate s = true
  · exact FiniteSeedDecoder.shapeGate_sound s hg
  · simp [parse, hg] at h

def Program.interpret (P : Program) (s : Seed) : DecodedSeed s where
  family := P.generator.family
  scales := P.generator.scales
  bucket := bucket s
  rankTerms := fun k p =>
    ((P.rules.filter (fun r => r.tag == tagNumber (bucket s k p))).map
      (fun r => (r.depth.value k p, r.rank.value k p)))

/-- The semantics are fixed before sampling. No post-hit choice of family. -/
def registry : Registry :=
  fun s => (parse s).map (fun P => P.interpret s)

theorem registry_of_parse (s : Seed) (P : Program) (h : parse s = some P) :
    registry s = some (P.interpret s) := by
  simp [registry, h]

theorem routed_inside (P : Program) (s : Seed) (k : ℕ)
    (i : s.profile.Index) (p : ℕ)
    (hp : p ∈ (P.interpret s).bucketPrimes k (some i)) :
    (s.profile.cell i).left < (p : ℚ) / (k : ℚ) ∧
      (p : ℚ) / (k : ℚ) ≤ (s.profile.cell i).right := by
  apply bucket_inside s k p i
  exact (Finset.mem_filter.mp hp).2

/-- These six fields are the proof-bearing search payload. All other
certificate fields are discharged by the deterministic registry.
A finite proof-checker must supply actual proofs of these propositions;
the raw seed does not contain Boolean assertions of them. -/
structure RemainingProofs (s : Seed) (P : Program) : Prop where
  matrix_bound : ∀ k : ℕ, (P.interpret s).scales k →
    ∀ p ∈ (P.interpret s).family.smallPrimes k,
      (P.interpret s).family.cost k p ≤ (P.interpret s).bound k p
  height_bound : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (P.interpret s).scales k →
    ∀ i : s.profile.Index, ∀ p ∈ (P.interpret s).bucketPrimes k (some i),
      ((P.interpret s).bound k p : ℝ) ≤ (k : ℝ) * (s.profile.height i : ℝ)
  prime_window_bound : ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (P.interpret s).scales k →
      ∀ i : s.profile.Index, s.profile.windowMass k i ≤
        ((s.profile.width i : ℝ) + ε) * (k : ℝ)
  exceptional_bound : ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (P.interpret s).scales k →
      (P.interpret s).bucketCost k none ≤
        ((s.exceptionalBudget : ℝ) + ε) * (k : ℝ)^2
  raw_positive : ∀ k : ℕ, (P.interpret s).scales k →
    (P.interpret s).family.RawPositive k
  analytic_bound : ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (P.interpret s).scales k →
      Real.log ((P.interpret s).family.analyticFactor k) ≤
        -((energyThreshold : ℝ) - ε) * (k : ℝ)^2

/-- Assemble the verified seed only from an exact parser binding and
proofs of the remaining obligations. No choice or global RE is used. -/
def attach (s : Seed) (P : Program) (hparse : parse s = some P)
    (h : RemainingProofs s P) : VerifiedSeed registry s where
  decoded := P.interpret s
  decode_eq := registry_of_parse s P hparse
  certificate := {
    arithmetic := {
      profile_valid := (parse_shape s P hparse).1
      exceptional_nonneg := (parse_shape s P hparse).2
      cofinal := P.generator.scales_cofinal
      routed_inside := fun k _ i p hp => routed_inside P s k i p hp
      matrix_bound := h.matrix_bound
      height_bound := h.height_bound
      prime_window_bound := h.prime_window_bound
      exceptional_bound := h.exceptional_bound }
    admissible := fun k _ => P.generator.family_admissible k
    raw_positive := h.raw_positive
    analytic_bound := h.analytic_bound }

/-- Raw prefilter: finite syntax, exact rational geometry and negative score.
Passing this filter only yields a CANDIDATE. It is not a certified hit. -/
def decodeCandidate (word : List Bool) : Option Seed := do
  let s ← FiniteSeedDecoder.decodeWord word
  if FiniteSeedDecoder.prefilter s = true then
    match parse s with
    | none => none
    | some _ => some s
  else none

/-- External proof checker attachment. The supplied checker must return a
typed VerifiedSeed; a mere successful numerical test cannot implement it. -/
def protocol (check : (s : Seed) → Option (VerifiedSeed registry s)) :
    SearchProtocol registry where
  decode := decodeCandidate
  check := check

/-- Fixed-registry specialization of the existing master endpoint.
This theorem still does not assert existence of any accepted seed. -/
theorem ZETA7_L1_RNG_CONCRETE_IMPLICATION
    (h : ∃ s : Seed, ∃ P : Program,
      parse s = some P ∧ RemainingProofs s P ∧ s.scoreGate = true) :
    Irrational (riemannZeta (7 : ℂ)).re := by
  obtain ⟨s, P, hp, hc, hg⟩ := h
  exact ZETA7_L1_RNG_MASTER_IMPLICATION registry
    ⟨s, ⟨⟨attach s P hp hc⟩, hg⟩⟩

end ConcreteRegistry
end Zeta7Spine.L1RNG
