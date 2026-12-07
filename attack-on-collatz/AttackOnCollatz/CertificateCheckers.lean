import AttackOnCollatz.CertificateCore

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz
namespace Certificate

/-- Data-only basin witness emitted by an untrusted external generator. -/
structure RawBasinPrimeCert where
  p : ℕ
  steps : ℕ

def RawBasinPrimeCert.Valid (cert : RawBasinPrimeCert) (a : ℕ) : Prop :=
  Nat.Prime cert.p ∧ iterate cert.steps cert.p = a

def RawBasinPrimeCert.check (cert : RawBasinPrimeCert) (a : ℕ) : Bool :=
  decide (cert.Valid a)

theorem RawBasinPrimeCert.check_sound {cert : RawBasinPrimeCert} {a : ℕ}
    (h : cert.check a = true) : BasinPrimeCert a := by
  have hv : cert.Valid a := by
    exact of_decide_eq_true (by simpa [RawBasinPrimeCert.check] using h)
  exact ⟨cert.p, hv.1, cert.steps, hv.2⟩

/-- Data-only strict prime-descent witness. -/
structure RawPrimeDescentCert where
  q : ℕ
  pSteps : ℕ
  qSteps : ℕ

def RawPrimeDescentCert.Valid (cert : RawPrimeDescentCert) (p : ℕ) : Prop :=
  Nat.Prime cert.q ∧ cert.q < p ∧
    iterate cert.pSteps p = iterate cert.qSteps cert.q

def RawPrimeDescentCert.check (cert : RawPrimeDescentCert) (p : ℕ) : Bool :=
  decide (cert.Valid p)

theorem RawPrimeDescentCert.check_sound {cert : RawPrimeDescentCert} {p : ℕ}
    (h : cert.check p = true) : PrimeDescentCert p := by
  have hv : cert.Valid p := by
    exact of_decide_eq_true (by simpa [RawPrimeDescentCert.check] using h)
  exact
    ⟨cert.q, hv.1, hv.2.1, cert.pSteps, cert.qSteps, hv.2.2⟩

/-- Data-only direct-hit witness, useful when a prime orbit literally reaches
a smaller prime rather than merely coalescing with it. -/
structure RawDirectPrimeDescentCert where
  q : ℕ
  steps : ℕ

def RawDirectPrimeDescentCert.Valid
    (cert : RawDirectPrimeDescentCert) (p : ℕ) : Prop :=
  Nat.Prime cert.q ∧ cert.q < p ∧ iterate cert.steps p = cert.q

def RawDirectPrimeDescentCert.check
    (cert : RawDirectPrimeDescentCert) (p : ℕ) : Bool :=
  decide (cert.Valid p)

theorem RawDirectPrimeDescentCert.check_sound
    {cert : RawDirectPrimeDescentCert} {p : ℕ}
    (h : cert.check p = true) : DirectPrimeDescentCert p := by
  have hv : cert.Valid p := by
    exact of_decide_eq_true
      (by simpa [RawDirectPrimeDescentCert.check] using h)
  exact ⟨cert.q, hv.1, hv.2.1, cert.steps, hv.2.2⟩

/-- A global raw basin-certificate stream plus a proof that every emitted
finite datum passes the Boolean checker. -/
structure CheckedRawBasinPrimeGenerator where
  cert :
    ∀ a : ℕ, 0 < a → a % 3 ≠ 0 → RawBasinPrimeCert
  checked :
    ∀ a : ℕ, ∀ ha : 0 < a, ∀ hthree : a % 3 ≠ 0,
      (cert a ha hthree).check a = true

def CheckedRawBasinPrimeGenerator.toGenerator
    (raw : CheckedRawBasinPrimeGenerator) : BasinPrimeGenerator :=
  fun a ha hthree =>
    RawBasinPrimeCert.check_sound (raw.checked a ha hthree)

/-- A global raw coalescence-certificate stream plus checker evidence. -/
structure CheckedRawPrimeDescentGenerator where
  cert :
    ∀ p : ℕ, Nat.Prime p → 2 < p → RawPrimeDescentCert
  checked :
    ∀ p : ℕ, ∀ hp : Nat.Prime p, ∀ htwo : 2 < p,
      (cert p hp htwo).check p = true

def CheckedRawPrimeDescentGenerator.toGenerator
    (raw : CheckedRawPrimeDescentGenerator) : PrimeDescentGenerator :=
  fun p hp htwo =>
    RawPrimeDescentCert.check_sound (raw.checked p hp htwo)

/-- Direct-hit version of the global checked raw stream. -/
structure CheckedRawDirectPrimeDescentGenerator where
  cert :
    ∀ p : ℕ, Nat.Prime p → 2 < p → RawDirectPrimeDescentCert
  checked :
    ∀ p : ℕ, ∀ hp : Nat.Prime p, ∀ htwo : 2 < p,
      (cert p hp htwo).check p = true

def CheckedRawDirectPrimeDescentGenerator.toGenerator
    (raw : CheckedRawDirectPrimeDescentGenerator) :
    DirectPrimeDescentGenerator :=
  fun p hp htwo =>
    RawDirectPrimeDescentCert.check_sound (raw.checked p hp htwo)

end Certificate
end AttackOnCollatz
