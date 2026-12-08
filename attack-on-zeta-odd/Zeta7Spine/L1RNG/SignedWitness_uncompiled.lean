import Zeta7Spine.L1RNG.MasterImplication_uncompiled

/-!
B04. Snipa signed-witness adapter and finite-word search protocol.
The decoder and proof-producing checker are interfaces. No RNG sampling,
search, concrete checker, or existence theorem is executed or claimed.
-/

set_option autoImplicit false

namespace Zeta7Spine.L1RNG

def signedWitness {R : Registry} {s : Seed}
    (v : Option (VerifiedSeed R s)) : ℚ :=
  match v with
  | none => 1
  | some _ => s.score - energyThreshold

theorem certifiedHit_of_negative {R : Registry} {s : Seed}
    (v : Option (VerifiedSeed R s)) (h : signedWitness v < 0) :
    CertifiedHit R s := by
  cases v with
  | none => norm_num [signedWitness] at h
  | some v =>
      apply certifiedHit_of_verified v
      exact sub_neg.mp (by simpa only [signedWitness] using h)

theorem signedWitness_sound {R : Registry} {s : Seed}
    (v : Option (VerifiedSeed R s)) (h : signedWitness v < 0) :
    Irrational (riemannZeta (7 : ℂ)).re :=
  ZETA7_L1_RNG_MASTER_IMPLICATION R ⟨s, certifiedHit_of_negative v h⟩

theorem rational_obstruction {R : Registry} {s : Seed}
    (v : Option (VerifiedSeed R s))
    (h : ¬ Irrational (riemannZeta (7 : ℂ)).re) :
    0 ≤ signedWitness v :=
  le_of_not_gt (fun hn => h (signedWitness_sound v hn))

/-- Each finite bit word has positive mass in the geometric-length law:
sample n with mass 2^(-n-1), then n independent fair bits. -/
def wordWeight (word : List Bool) : ℚ :=
  ((1 : ℚ) / 2) ^ (2 * word.length + 1)

theorem wordWeight_pos (word : List Bool) : 0 < wordWeight word :=
  pow_pos (by norm_num : (0 : ℚ) < 1 / 2) _

/-- Finite-word decoder and typed proof-checker boundary. The checker may
reject on malformed input or resource exhaustion; it cannot return a
bare Boolean in place of the proof-bearing value. -/
structure SearchProtocol (R : Registry) where
  decode : List Bool → Option Seed
  check : (s : Seed) → Option (VerifiedSeed R s)

structure Accepted (R : Registry) where
  seed : Seed
  evidence : VerifiedSeed R seed
  score_pass : seed.scoreGate = true

def trial {R : Registry} (P : SearchProtocol R)
    (word : List Bool) : Option (Accepted R) :=
  match P.decode word with
  | none => none
  | some s =>
      if h : s.scoreGate = true then
        match P.check s with
        | none => none
        | some v => some ⟨s, v, h⟩
      else none

theorem accepted_sound {R : Registry} (a : Accepted R) :
    Irrational (riemannZeta (7 : ℂ)).re :=
  ZETA7_L1_RNG_MASTER_IMPLICATION R ⟨a.seed, ⟨⟨a.evidence⟩, a.score_pass⟩⟩

theorem trial_sound {R : Registry} (P : SearchProtocol R) (word : List Bool)
    (h : ∃ a : Accepted R, trial P word = some a) :
    Irrational (riemannZeta (7 : ℂ)).re := by
  obtain ⟨a, _⟩ := h
  exact accepted_sound a

end Zeta7Spine.L1RNG
