import Zeta7Spine.L1RNG.DenominatorTemplate_uncompiled
import Zeta7Spine.L1RNG.HeightTemplate_uncompiled
import Zeta7Spine.L1RNG.PrimeWindowTemplate_uncompiled
import Zeta7Spine.L1RNG.ExceptionalTemplate_uncompiled

/-!
B06. Proof-template assembly for the fixed registry.
The numerical height check is finite and exact. Local coefficient caps,
the eventual exceptional product inequality, and actual-zeta analytic
facts still need proofs. The ordinary PNT attachment is shared.
No certificate inhabitant or seed hit is supplied.
-/

set_option autoImplicit false
noncomputable section

namespace Zeta7Spine.L1RNG.ConcreteRegistry
namespace ProofTemplates

structure Packet (s : Seed) (P : Program) where
  cutoff : ℕ
  windowMultiplier : s.profile.Index → ℕ
  height_pass : HeightTemplate.heightGate s P cutoff windowMultiplier = true
  exceptionalNumerator : ℕ
  exceptionalDenominator : ℕ
  exceptionalDenominator_pos : 0 < exceptionalDenominator
  exceptional_allowance :
    (exceptionalNumerator : ℚ) / (exceptionalDenominator : ℚ) ≤ s.exceptionalBudget
  coefficient_cap : ∀ k : ℕ, (P.interpret s).scales k →
    ∀ p ∈ (P.interpret s).family.smallPrimes k,
    ∀ i ∈ ((P.interpret s).family.normalized k).support,
      (((P.interpret s).family.normalized k).coeff i).den.factorization p ≤
        (P.interpret s).bound k p
  exceptional_product : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (P.interpret s).scales k →
    (ExceptionalTemplate.rankProduct (P.interpret s) k)^exceptionalDenominator ≤
      2^(exceptionalNumerator*k^2)
  raw_positive : ∀ k : ℕ, (P.interpret s).scales k →
    (P.interpret s).family.RawPositive k
  analytic_bound : ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (P.interpret s).scales k →
      Real.log ((P.interpret s).family.analyticFactor k) ≤
        -((energyThreshold : ℝ) - ε) * (k : ℝ)^2

theorem matrix_bound {s : Seed} {P : Program} (C : Packet s P)
    (k : ℕ) (hk : (P.interpret s).scales k)
    (p : ℕ) (hp : p ∈ (P.interpret s).family.smallPrimes k) :
    (P.interpret s).family.cost k p ≤ (P.interpret s).bound k p :=
  (DenominatorTemplate.actual_cost_le_iff
    (P.interpret s).family k p ((P.interpret s).bound k p)).mpr
      (C.coefficient_cap k hk p hp)

def remaining {s : Seed} {P : Program} (hp : parse s = some P)
    (hPNT : PrimeWindowTemplate.ThetaPNT) (C : Packet s P) :
    RemainingProofs s P where
  matrix_bound := matrix_bound C
  height_bound := ⟨C.cutoff, fun k hk _ =>
    HeightTemplate.heightGate_sound s P C.cutoff C.windowMultiplier C.height_pass k hk⟩
  prime_window_bound := by
    intro ε he
    obtain ⟨N, hN⟩ := PrimeWindowTemplate.window_bound hPNT s.profile
      (parse_shape s P hp).1 ε he
    exact ⟨N, fun k hk _ => hN k hk⟩
  exceptional_bound := by
    intro ε he
    obtain ⟨N, hN⟩ := C.exceptional_product
    refine ⟨N, ?_⟩
    intro k hk hscale
    have h := ExceptionalTemplate.bound_of_integer_gate (P.interpret s)
      k C.exceptionalNumerator C.exceptionalDenominator
      C.exceptionalDenominator_pos C.exceptional_allowance
      (fun p hp => matrix_bound C k hscale p hp) (hN k hk hscale)
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right he.le) (sq_nonneg (k : ℝ)))
  raw_positive := C.raw_positive
  analytic_bound := C.analytic_bound

/-- The shared ordinary PNT proof can be attached once. Each finite seed
then needs its own proof packet and exact negative score. -/
theorem ZETA7_L1_RNG_TEMPLATE_IMPLICATION
    (hPNT : PrimeWindowTemplate.ThetaPNT)
    (h : ∃ s : Seed, ∃ P : Program,
      parse s = some P ∧ Nonempty (Packet s P) ∧ s.scoreGate = true) :
    Irrational (riemannZeta (7 : ℂ)).re := by
  obtain ⟨s, P, hp, ⟨C⟩, hg⟩ := h
  exact ZETA7_L1_RNG_CONCRETE_IMPLICATION
    ⟨s, P, hp, remaining hp hPNT C, hg⟩

end ProofTemplates
end Zeta7Spine.L1RNG.ConcreteRegistry
