import Zeta7Spine.L1RNG.RationalProfile_uncompiled

/-!
E04. Total finite-word grammar and exact rational prefilter.
This is search infrastructure, not a proof of the existence of a hit.
The unary token format is deliberately simple and versioned; it is not
intended to be an efficient compressed encoding. No word is sampled here.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Zeta7Spine.L1RNG
namespace FiniteSeedDecoder

/-- Prefix-free natural token: n true bits followed by one false bit. -/
def unary : ℕ → List Bool
  | 0 => [false]
  | n + 1 => true :: unary n

def encodeTokens : List ℕ → List Bool
  | [] => []
  | n :: ns => unary n ++ encodeTokens ns

/-- Reject an unfinished unary token. Every recursive call consumes a bit. -/
def decodeAux : List Bool → ℕ → List ℕ → Option (List ℕ)
  | [], n, acc => if n = 0 then some acc.reverse else none
  | true :: bs, n, acc => decodeAux bs (n + 1) acc
  | false :: bs, n, acc => decodeAux bs 0 (n :: acc)

def decodeTokens (word : List Bool) : Option (List ℕ) :=
  decodeAux word 0 []

theorem decodeAux_unary (n a : ℕ) (tail : List Bool) (acc : List ℕ) :
    decodeAux (unary n ++ tail) a acc =
      decodeAux tail 0 ((a + n) :: acc) := by
  induction n generalizing a with
  | zero => simp [unary, decodeAux]
  | succ n ih =>
    change decodeAux (unary n ++ tail) (a + 1) acc = _
    rw [ih]
    have h : a + 1 + n = a + (n + 1) := by omega
    rw [h]

theorem decodeAux_encode (ns : List ℕ) (acc : List ℕ) :
    decodeAux (encodeTokens ns) 0 acc = some (acc.reverse ++ ns) := by
  induction ns generalizing acc with
  | nil => simp [encodeTokens, decodeAux]
  | cons n ns ih =>
    rw [encodeTokens, decodeAux_unary, Nat.zero_add, ih]
    simp [List.reverse_cons, List.append_assoc]

theorem decodeTokens_encode (ns : List ℕ) :
    decodeTokens (encodeTokens ns) = some ns := by
  simpa [decodeTokens] using decodeAux_encode ns []

/-- Nonnegative rational n/(d+1); every nonnegative rational has such an
encoding. There is no division-by-zero case in the grammar. -/
def rat (n d : ℕ) : ℚ := (n : ℚ) / ((d + 1 : ℕ) : ℚ)

def decodeCells : List ℕ → Option (List ProfileCell)
  | [] => some []
  | a :: b :: c :: d :: e :: f :: rest => do
      let tail ← decodeCells rest
      pure ({ left := rat a b, right := rat c d, height := rat e f } :: tail)
  | _ => none

/-- Version 1 token grammar:
    [1, generatorLength, rankLength, sigmaNum, sigmaDenMinusOne]
    ++ generatorCode ++ rankRuleCode ++ six tokens per cell.
The lengths must fit the supplied word and the cell suffix must parse
completely. This decoder does not accept a theorem or a claimed Boolean
as a mathematical certificate. -/
def decodePacket (tokens : List ℕ) : Option Seed :=
  match tokens with
  | version :: ng :: nr :: sn :: sd :: rest =>
    if version ≠ 1 ∨ ng + nr > rest.length then none else
      let gen := rest.take ng
      let rem := rest.drop ng
      let rules := rem.take nr
      let suffix := rem.drop nr
      do
        let cells ← decodeCells suffix
        pure { generatorCode := gen
               rankRuleCode := rules
               profile := { cells := cells }
               exceptionalBudget := rat sn sd }
  | _ => none

def decodeWord (word : List Bool) : Option Seed := do
  let tokens ← decodeTokens word
  decodePacket tokens

theorem decodeWord_encode (tokens : List ℕ) :
    decodeWord (encodeTokens tokens) = decodePacket tokens := by
  simp [decodeWord, decodeTokens_encode]

/-- Boolean shape checking is independent of the analytic/arithmetic
certificate. Every quantifier below is over the finite cell list. -/
def Shape (P : RationalProfile) : Prop :=
  (∀ i : P.Index,
    0 ≤ (P.cell i).left ∧
    (P.cell i).left ≤ (P.cell i).right ∧
    (P.cell i).right ≤ (1 : ℚ) / 5 ∧
    0 ≤ P.height i) ∧
  (∀ i j : P.Index, i ≠ j →
    (P.cell i).right ≤ (P.cell j).left ∨
      (P.cell j).right ≤ (P.cell i).left) ∧
  (∑ i : P.Index, P.width i) = (1 : ℚ) / 5

instance (P : RationalProfile) : Decidable (Shape P) := by
  unfold Shape
  infer_instance

def shapeGate (s : Seed) : Bool :=
  decide (Shape s.profile ∧ 0 ≤ s.exceptionalBudget)

theorem shapeGate_sound (s : Seed) (h : shapeGate s = true) :
    s.profile.Valid ∧ 0 ≤ s.exceptionalBudget := by
  change decide (Shape s.profile ∧ 0 ≤ s.exceptionalBudget) = true at h
  have hs : Shape s.profile ∧ 0 ≤ s.exceptionalBudget :=
    of_decide_eq_true h
  rcases hs with ⟨⟨hc, hd, hw⟩, he⟩
  refine ⟨⟨?_, ?_, ?_, ?_, hd, hw⟩, he⟩
  · intro i
    exact (hc i).1
  · intro i
    exact (hc i).2.1
  · intro i
    exact (hc i).2.2.1
  · intro i
    exact (hc i).2.2.2

def prefilter (s : Seed) : Bool :=
  shapeGate s && s.scoreGate

theorem prefilter_sound (s : Seed) (h : prefilter s = true) :
    s.profile.Valid ∧ 0 ≤ s.exceptionalBudget ∧ s.score < energyThreshold := by
  have hg : shapeGate s = true ∧ s.scoreGate = true :=
    by simpa only [prefilter, Bool.and_eq_true] using h
  obtain ⟨hp, he⟩ := shapeGate_sound s hg.1
  exact ⟨hp, he, (Seed.scoreGate_iff s).mp hg.2⟩

end FiniteSeedDecoder
end Zeta7Spine.L1RNG
