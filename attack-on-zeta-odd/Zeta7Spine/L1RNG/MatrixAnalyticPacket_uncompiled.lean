import Zeta7Spine.L1RNG.ProofTemplates_uncompiled
import Zeta7Spine.L1RNG.BorderedRankTemplate_uncompiled
import Zeta7Spine.L1RNG.AnalyticFactorTemplate_uncompiled

/-!
B07. Refine the previous proof packet by replacing the local coefficient
cap with actual bordered rank certificates, and splitting the analytic
estimate into normalized energy and large-prime cost. Each provider
remains explicit and tied to the same fixed decoded seed.
Prepared source; no successful packet is constructed.
-/

set_option autoImplicit false
noncomputable section

namespace Zeta7Spine.L1RNG.ConcreteRegistry.MatrixAnalyticPacket

structure Packet (s : Seed) (P : Program) where
  cutoff : ℕ
  windowMultiplier : s.profile.Index → ℕ
  height_pass : HeightTemplate.heightGate s P cutoff windowMultiplier = true
  exceptionalNumerator : ℕ
  exceptionalDenominator : ℕ
  exceptionalDenominator_pos : 0 < exceptionalDenominator
  exceptional_allowance :
    (exceptionalNumerator : ℚ) / (exceptionalDenominator : ℚ) ≤ s.exceptionalBudget
  rank_certificate : ∀ k : ℕ, (P.interpret s).scales k →
    ∀ p ∈ (P.interpret s).family.smallPrimes k,
      Nonempty (BorderedRankTemplate.Certificate (P.interpret s).family
        k p ((P.interpret s).bound k p))
  exceptional_product : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (P.interpret s).scales k →
    (ExceptionalTemplate.rankProduct (P.interpret s) k)^exceptionalDenominator ≤
      2^(exceptionalNumerator*k^2)
  analytic : AnalyticFactorTemplate.NormalizedComponents
    (P.interpret s).family (P.interpret s).scales

def toProofPacket {s : Seed} {P : Program} (c : Packet s P) :
    ProofTemplates.Packet s P where
  cutoff := c.cutoff
  windowMultiplier := c.windowMultiplier
  height_pass := c.height_pass
  exceptionalNumerator := c.exceptionalNumerator
  exceptionalDenominator := c.exceptionalDenominator
  exceptionalDenominator_pos := c.exceptionalDenominator_pos
  exceptional_allowance := c.exceptional_allowance
  coefficient_cap := by
    intro k hk p hp
    obtain ⟨r⟩ := c.rank_certificate k hk p hp
    exact (DenominatorTemplate.actual_cost_le_iff _ k p _).mp
      (r.sound ((P.interpret s).family.prime_of_mem_small k p hp))
  exceptional_product := c.exceptional_product
  raw_positive := c.analytic.raw_positive
  analytic_bound := c.analytic.sound

theorem ZETA7_L1_RNG_BORDERED_IMPLICATION
    (hPNT : PrimeWindowTemplate.ThetaPNT)
    (h : ∃ s : Seed, ∃ P : Program,
      parse s = some P ∧ Nonempty (Packet s P) ∧ s.scoreGate = true) :
    Irrational (riemannZeta (7 : ℂ)).re := by
  obtain ⟨s, P, hp, ⟨c⟩, hg⟩ := h
  exact ProofTemplates.ZETA7_L1_RNG_TEMPLATE_IMPLICATION hPNT
    ⟨s, P, hp, ⟨toProofPacket c⟩, hg⟩

end Zeta7Spine.L1RNG.ConcreteRegistry.MatrixAnalyticPacket
