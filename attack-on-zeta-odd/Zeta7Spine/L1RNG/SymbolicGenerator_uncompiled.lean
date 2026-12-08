import Zeta7Spine.L1RNG.ColumnDepthTemplate_uncompiled
import Zeta7Spine.L1RNG.MatrixAnalyticPacket_uncompiled

/-!
B08. A finite basis language and symbolic matrix certificate generator.
The basis is generated deterministically for every (K,p). Its invertibility,
the exact actual characteristic identity, and the border integrality are
theorems. The remaining seed proof must bound the generated depth sum
uniformly; a finite favorable evaluation is not that proof.
Prepared source; uncompiled; no hit search.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Polynomial

namespace Zeta7Spine.L1RNG.ConcreteRegistry.SymbolicGenerator

/-- Restricted first basis language. It includes the identity and
periodic/linear powers of p. It is not complete for rational bases. -/
structure BasisRecipe where
  periodMinusOne : ℕ
  periodicStep : ℕ
  linearStep : ℕ
  linearDivisorMinusOne : ℕ
  reverse : Bool

def decodeBasis : List ℕ → Option BasisRecipe
  | [m, a, b, d, flag] =>
    if flag ≤ 1 then
      some ⟨m, a, b, d, flag == 1⟩
    else none
  | _ => none

def exponent (r : BasisRecipe) (j : ℕ) : ℕ :=
  r.periodicStep * (j % (r.periodMinusOne + 1)) +
    r.linearStep * j / (r.linearDivisorMinusOne + 1)

def diagonalValue (r : BasisRecipe) (p j : ℕ) : ℚ :=
  if r.reverse then ((p : ℚ) ^ exponent r j)⁻¹
  else (p : ℚ) ^ exponent r j

def basis (r : BasisRecipe) (p h : ℕ) : Matrix (Fin h) (Fin h) ℚ :=
  Matrix.diagonal (fun j => diagonalValue r p j.val)

theorem diagonalValue_ne_zero (r : BasisRecipe) {p : ℕ}
    (hp : Nat.Prime p) (j : ℕ) : diagonalValue r p j ≠ 0 := by
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold diagonalValue
  split
  · exact inv_ne_zero (pow_ne_zero _ hpQ)
  · exact pow_ne_zero _ hpQ

theorem basis_det_ne_zero (r : BasisRecipe) {p : ℕ}
    (hp : Nat.Prime p) (h : ℕ) : (basis r p h).det ≠ 0 := by
  rw [basis, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => diagonalValue_ne_zero r hp j.val)

def generatedPencil (P : Program) (r : BasisRecipe) (k p : ℕ) :
    Matrix (Fin (P.generator.family.dimension k))
      (Fin (P.generator.family.dimension k)) ℚ[X] :=
  CharacteristicPencil.pencil
    (CharacteristicPencil.conjugate (CharacteristicPencil.state P.generator.family k)
      (basis r p (P.generator.family.dimension k)))

def generatedDepth (P : Program) (r : BasisRecipe) (k p : ℕ) : ℕ :=
  ColumnDepthTemplate.totalDepth (generatedPencil P r k p) p

theorem generated_det (P : Program) (r : BasisRecipe) (k p : ℕ)
    (hp : Nat.Prime p) :
    (generatedPencil P r k p).det = P.generator.family.normalized k ∨
      (generatedPencil P r k p).det = -(P.generator.family.normalized k) :=
  CharacteristicPencil.generated_signed_pencil P.generator k
    (basis r p (P.generator.family.dimension k)) (basis_det_ne_zero r hp _)

def generatedCertificate (s : Seed) (P : Program) (r : BasisRecipe)
    (k p : ℕ) (hp : Nat.Prime p)
    (hb : generatedDepth P r k p ≤ (P.interpret s).bound k p) :
    BorderedRankTemplate.Certificate (P.interpret s).family
      k p ((P.interpret s).bound k p) :=
  ColumnDepthTemplate.certificate _ k p _ (generatedPencil P r k p)
    hp (generated_det P r k p hp) hb

/-- Version 2 finite packet: 2, five basis tokens, then the complete
version-1 seed packet. Raw candidate admission still requires a proof. -/
structure SymbolicSeed where
  seed : Seed
  basisCode : List ℕ

def decodePacket (tokens : List ℕ) : Option SymbolicSeed :=
  match tokens with
  | 2 :: m :: a :: b :: d :: flag :: rest => do
      let _ ← decodeBasis [m, a, b, d, flag]
      let s ← FiniteSeedDecoder.decodePacket rest
      pure ⟨s, [m, a, b, d, flag]⟩
  | _ => none

def decodeWord (word : List Bool) : Option SymbolicSeed := do
  let tokens ← FiniteSeedDecoder.decodeTokens word
  decodePacket tokens

theorem decodeWord_encode (tokens : List ℕ) :
    decodeWord (FiniteSeedDecoder.encodeTokens tokens) = decodePacket tokens := by
  simp [decodeWord, FiniteSeedDecoder.decodeTokens_encode]

/-- All rank certificate matrices are generated from the exact program
and finite basis code. Only the universal generated depth estimate
remains in place of arbitrary rank certificate providers. -/
structure Packet (s : SymbolicSeed) (P : Program) where
  recipe : BasisRecipe
  recipe_binding : decodeBasis s.basisCode = some recipe
  cutoff : ℕ
  windowMultiplier : s.seed.profile.Index → ℕ
  height_pass :
    HeightTemplate.heightGate s.seed P cutoff windowMultiplier = true
  exceptionalNumerator : ℕ
  exceptionalDenominator : ℕ
  exceptionalDenominator_pos : 0 < exceptionalDenominator
  exceptional_allowance :
    (exceptionalNumerator : ℚ) / (exceptionalDenominator : ℚ) ≤ s.seed.exceptionalBudget
  depth_bound : ∀ k : ℕ, (P.interpret s.seed).scales k →
    ∀ p ∈ (P.interpret s.seed).family.smallPrimes k,
      generatedDepth P recipe k p ≤ (P.interpret s.seed).bound k p
  exceptional_product : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (P.interpret s.seed).scales k →
    (ExceptionalTemplate.rankProduct (P.interpret s.seed) k)^exceptionalDenominator ≤
      2^(exceptionalNumerator*k^2)
  analytic : AnalyticFactorTemplate.NormalizedComponents
    (P.interpret s.seed).family (P.interpret s.seed).scales

def toBorderedPacket {s : SymbolicSeed} {P : Program} (c : Packet s P) :
    MatrixAnalyticPacket.Packet s.seed P where
  cutoff := c.cutoff
  windowMultiplier := c.windowMultiplier
  height_pass := c.height_pass
  exceptionalNumerator := c.exceptionalNumerator
  exceptionalDenominator := c.exceptionalDenominator
  exceptionalDenominator_pos := c.exceptionalDenominator_pos
  exceptional_allowance := c.exceptional_allowance
  rank_certificate := fun k hk p hp => ⟨generatedCertificate s.seed P c.recipe k p
    ((P.interpret s.seed).family.prime_of_mem_small k p hp)
    (c.depth_bound k hk p hp)⟩
  exceptional_product := c.exceptional_product
  analytic := c.analytic

/-- The fixed basis language is attached to the existing one-hit receiver.
An accepted word carries the actual proofs; there is no hit assertion. -/
theorem ZETA7_L1_RNG_SYMBOLIC_IMPLICATION
    (hPNT : PrimeWindowTemplate.ThetaPNT)
    (h : ∃ word : List Bool, ∃ s : SymbolicSeed, ∃ P : Program,
      decodeWord word = some s ∧ parse s.seed = some P ∧
        Nonempty (Packet s P) ∧ s.seed.scoreGate = true) :
    Irrational (riemannZeta (7 : ℂ)).re := by
  obtain ⟨_, s, P, _, hp, ⟨c⟩, hg⟩ := h
  exact MatrixAnalyticPacket.ZETA7_L1_RNG_BORDERED_IMPLICATION hPNT
    ⟨s.seed, P, hp, ⟨toBorderedPacket c⟩, hg⟩

end Zeta7Spine.L1RNG.ConcreteRegistry.SymbolicGenerator
