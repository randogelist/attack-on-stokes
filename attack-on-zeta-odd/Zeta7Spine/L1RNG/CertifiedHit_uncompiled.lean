import Zeta7Spine.L1RNG.AsymptoticTransfer_uncompiled

/-!
B02. Proof-bearing admission. Raw seed data is finite. A checked proof
must bind the decoded family to the fixed registry and discharge its
actual universal obligations. This file does not decide those obligations.
-/

set_option autoImplicit false
noncomputable section

namespace Zeta7Spine.L1RNG

structure Certificate {s : Seed} (d : DecodedSeed s) : Prop where
  arithmetic : ArithmeticCertificate d
  admissible : ∀ k : ℕ, d.scales k → d.family.AdmissibleAt k
  raw_positive : ∀ k : ℕ, d.scales k → d.family.RawPositive k
  analytic_bound : ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → d.scales k →
      Real.log (d.family.analyticFactor k) ≤
        -((energyThreshold : ℝ) - ε) * (k : ℝ) ^ (2 : ℕ)

/-- Typed result of a sound certificate verifier, not a Boolean assertion
of the analytic or arithmetic asymptotics. -/
structure VerifiedSeed (R : Registry) (s : Seed) where
  decoded : DecodedSeed s
  decode_eq : R s = some decoded
  certificate : Certificate decoded

/-- The strict score gate is decidable; the existence of the required
proof-bearing certificate is not assumed decidable. -/
def CertifiedHit (R : Registry) (s : Seed) : Prop :=
  Nonempty (VerifiedSeed R s) ∧ s.scoreGate = true

theorem certifiedHit_of_verified {R : Registry} {s : Seed}
    (v : VerifiedSeed R s) (h : s.score < energyThreshold) :
    CertifiedHit R s :=
  ⟨⟨v⟩, (Seed.scoreGate_iff s).mpr h⟩

end Zeta7Spine.L1RNG
