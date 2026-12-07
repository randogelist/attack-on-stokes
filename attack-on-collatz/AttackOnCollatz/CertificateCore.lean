import AttackOnCollatz.MinimumCoupling

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz
namespace Certificate

/-- A finite forward-orbit hit. -/
def Reaches (n a : ℕ) : Prop :=
  ∃ t : ℕ, iterate t n = a

/-- The positive Collatz endpoint for the local shortcut map. -/
def ReachesOne (n : ℕ) : Prop :=
  Reaches n 1

/-- Two forward orbits meet, possibly at different times. -/
def Coalesces (m n : ℕ) : Prop :=
  ∃ r s : ℕ, iterate r m = iterate s n

/-- The universal positive Collatz statement for the local shortcut map. -/
def PositiveCollatz : Prop :=
  ∀ n : ℕ, 0 < n → ReachesOne n

theorem reaches_refl (n : ℕ) : Reaches n n :=
  ⟨0, rfl⟩

theorem reaches_of_iterate (t n : ℕ) : Reaches n (iterate t n) :=
  ⟨t, rfl⟩

theorem reaches_trans {a b c : ℕ}
    (hab : Reaches a b) (hbc : Reaches b c) : Reaches a c := by
  obtain ⟨r, hr⟩ := hab
  obtain ⟨s, hs⟩ := hbc
  refine ⟨r + s, ?_⟩
  rw [AttackOnCollatz.iterate_add r s a, hr, hs]

theorem reachesOne_one : ReachesOne 1 :=
  ⟨0, rfl⟩

theorem reachesOne_two : ReachesOne 2 :=
  ⟨1, rfl⟩

/-- Once an orbit reaches one, every one-step tail also reaches one.
The only exceptional case is a zero-length witness at `1`; its next shortcut
value is `2`, which returns to `1` in one step. -/
theorem reachesOne_step {n : ℕ} (h : ReachesOne n) :
    ReachesOne (step n) := by
  obtain ⟨t, ht⟩ := h
  cases t with
  | zero =>
      change n = 1 at ht
      subst n
      exact reachesOne_two
  | succ t =>
      change iterate t (step n) = 1 at ht
      exact ⟨t, ht⟩

/-- Every forward tail of a convergent orbit is convergent. -/
theorem reachesOne_iterate {n : ℕ} (h : ReachesOne n) :
    ∀ t : ℕ, ReachesOne (iterate t n) := by
  intro t
  induction t generalizing n with
  | zero =>
      simpa [iterate] using h
  | succ t ih =>
      change ReachesOne (iterate t (step n))
      exact ih (reachesOne_step h)

/-- Convergence transfers across a finite coalescence witness. -/
theorem reachesOne_of_coalesces_left {m n : ℕ}
    (hcoal : Coalesces m n) (hn : ReachesOne n) : ReachesOne m := by
  obtain ⟨r, s, hmeet⟩ := hcoal
  have htail : ReachesOne (iterate s n) :=
    reachesOne_iterate hn s
  rw [← hmeet] at htail
  exact reaches_trans (reaches_of_iterate r m) htail

/-- A target-admissibility witness for the Mazur/AHVR basin interface. -/
structure ThreeEscapeCert (n : ℕ) where
  steps : ℕ
  positive : 0 < iterate steps n
  notDivisibleByThree : iterate steps n % 3 ≠ 0

/-- A prime together with an exact finite path into the target basin. -/
structure BasinPrimeCert (a : ℕ) where
  p : ℕ
  prime_p : Nat.Prime p
  steps : ℕ
  hit : iterate steps p = a

/-- A strict smaller-prime coalescence witness. -/
structure PrimeDescentCert (p : ℕ) where
  q : ℕ
  prime_q : Nat.Prime q
  smaller : q < p
  pSteps : ℕ
  qSteps : ℕ
  meet : iterate pSteps p = iterate qSteps q

/-- Stronger direct-hit form, convenient for externally generated certificates. -/
structure DirectPrimeDescentCert (p : ℕ) where
  q : ℕ
  prime_q : Nat.Prime q
  smaller : q < p
  steps : ℕ
  hit : iterate steps p = q

def DirectPrimeDescentCert.toPrimeDescentCert {p : ℕ}
    (cert : DirectPrimeDescentCert p) : PrimeDescentCert p where
  q := cert.q
  prime_q := cert.prime_q
  smaller := cert.smaller
  pSteps := cert.steps
  qSteps := 0
  meet := by simpa [iterate] using cert.hit

/-- Effective prime production inside every positive `3`-admissible basin. -/
def BasinPrimeGenerator : Type :=
  ∀ a : ℕ, 0 < a → a % 3 ≠ 0 → BasinPrimeCert a

/-- Strict smaller-prime descent for every prime above the base prime `2`. -/
def PrimeDescentGenerator : Type :=
  ∀ p : ℕ, Nat.Prime p → 2 < p → PrimeDescentCert p

/-- Stronger direct-hit generator accepted by the same soundness spine. -/
def DirectPrimeDescentGenerator : Type :=
  ∀ p : ℕ, Nat.Prime p → 2 < p → DirectPrimeDescentCert p

def DirectPrimeDescentGenerator.toPrimeDescentGenerator
    (generator : DirectPrimeDescentGenerator) : PrimeDescentGenerator :=
  fun p hp htwo => (generator p hp htwo).toPrimeDescentCert

/-- Elementary escape from the residue class `0 mod 3`.
Even inputs descend by one halving step; an odd multiple of three leaves that
residue class after one shortcut step. -/
theorem threeEscapeGenerator :
    ∀ n : ℕ, 0 < n → ThreeEscapeCert n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases h3 : n % 3 ≠ 0
      · exact
          ⟨0, by simpa [iterate] using hn,
            by simpa [iterate] using h3⟩
      · have h3zero : n % 3 = 0 := by omega
        by_cases h2 : n % 2 = 0
        · have hhalfPos : 0 < n / 2 := by omega
          have hhalfLt : n / 2 < n := by omega
          obtain ⟨t, htPos, htThree⟩ :=
            ih (n / 2) hhalfLt hhalfPos
          have hstep : step n = n / 2 := by
            simp [step, h2]
          refine ⟨t + 1, ?_, ?_⟩
          · change 0 < iterate t (step n)
            rw [hstep]
            exact htPos
          · change iterate t (step n) % 3 ≠ 0
            rw [hstep]
            exact htThree
        · have h2one : n % 2 = 1 := by omega
          refine ⟨1, ?_, ?_⟩
          · change 0 < step n
            simp only [step, if_neg h2]
            omega
          · change step n % 3 ≠ 0
            simp only [step, if_neg h2]
            omega

end Certificate
end AttackOnCollatz
