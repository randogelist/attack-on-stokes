import PrimeHarness.main

/-!
# SinglePrimeGeneric

A verifier is fixed before the input prime is chosen. A single accepting
halt then supplies every level with that same prime. The exponent may vary.
The generic interface works for any characterized proposition. The real
specialization uses the nonnegative coefficient simplex at an arbitrary x.

This source imports only the generic package. It can coexist with the
earlier specialized module. No particular number, prime or starting stage
is built into the endpoint.
-/
set_option autoImplicit false

namespace PrimeHarness.SinglePrimeGeneric

/-- Bounded observations of a machine with one terminal state.
A false Boolean leaves the machine running. -/
def observeRun (F : ℕ → Bool) (p : ℕ) : ℕ → Option Unit
  | 0 => none
  | k + 1 => if F p then some () else observeRun F p k

def Halts (F : ℕ → Bool) (p : ℕ) : Prop :=
  ∃ fuel : ℕ, observeRun F p fuel = some ()

theorem halts_iff_true (F : ℕ → Bool) (p : ℕ) :
    Halts F p ↔ F p = true := by
  constructor
  · rintro ⟨fuel, h⟩
    by_contra hf
    have hn : ∀ k : ℕ, observeRun F p k = none := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [observeRun, hf, ih]
    rw [hn fuel] at h
    cases h
  · intro h
    exact ⟨1, by simp [observeRun, h]⟩

/-- The nontrivial requirement on F. A finite success must imply all levels. -/
def Sound (T : Test) (F : ℕ → Bool) : Prop :=
  ∀ p : ℕ, Halts F p → Nat.Prime p ∧ ∀ d : ℕ, HaltsTrue T p d

/-- Soundness and nonemptiness are separate obligations. -/
def Target (T : Test) (F : ℕ → Bool) : Prop :=
  Sound T F ∧ ∃ p : ℕ, Nat.Prime p ∧ Halts F p

structure Verifier (T : Test) where
  run : ℕ → Bool
  sound : Sound T run

/-- Every input that halts supplies powers of precisely the input prime. -/
theorem powers_of_halt {T : Test} (V : Verifier T) {p : ℕ}
    (h : Halts V.run p) :
    Nat.Prime p ∧ ∀ d : ℕ, ∃ k : ℕ, 0 < k ∧ T d (p ^ k) = true := by
  obtain ⟨hp, hall⟩ := V.sound p h
  exact ⟨hp, fun d => (PrimeHarness.halts_iff T p d).mp (hall d)⟩

/-- General endpoint. No arithmetic assumption on G is needed. -/
theorem goal_of_halt {H : Harness} {G : Prop} (A : Characterizes H G)
    (V : Verifier H.check) {p : ℕ} (h : Halts V.run p) : G := by
  obtain ⟨hp, hall⟩ := V.sound p h
  exact (A.fixed_base_iff hp.two_le).mp hall

theorem goal_of_target {H : Harness} {G : Prop} (A : Characterizes H G)
    {F : ℕ → Bool} (h : Target H.check F) : G := by
  obtain ⟨sound, p, _, hp⟩ := h
  exact goal_of_halt A ⟨F, sound⟩ hp

theorem over_rat {x : ℝ} (h : Transcendental ℤ x) :
    Transcendental ℚ x := by
  intro ha
  exact h ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ (x := x)).mpr ha)

/-- For a fixed verifier a single observed acceptance suffices. -/
theorem transcendental_of_halt {x : ℝ} (R : Rounding (massValue x))
    (V : Verifier R.test) {p : ℕ} (h : Halts V.run p) :
    Transcendental ℚ x :=
  over_rat (goal_of_halt (mass_characterizes R) V h)

/-- The existential prime is chosen before any level is queried. -/
theorem transcendental_of_target {x : ℝ} (R : Rounding (massValue x))
    {F : ℕ → Bool} (h : Target R.test F) : Transcendental ℚ x :=
  over_rat (goal_of_target (mass_characterizes R) h)

/-- The prime is the only external input to the installed verifier. -/
theorem halting_transcendence {x : ℝ} (R : Rounding (massValue x))
    (V : Verifier R.test) (h : ∃ p : ℕ, Nat.Prime p ∧ Halts V.run p) :
    Transcendental ℚ x :=
  transcendental_of_target R (F := V.run) ⟨V.sound, h⟩

/-- An algebraic input rules out every accepting run of a sound verifier. -/
theorem no_halt_of_algebraic {x : ℝ} (R : Rounding (massValue x))
    (V : Verifier R.test) (ha : IsAlgebraic ℚ x) (p : ℕ) :
    ¬ Halts V.run p :=
  fun h => transcendental_of_halt R V h ha

/-- A certified integer enclosure can be used as the rounding provider. -/
theorem transcendental_of_enclosure {x : ℝ} (E : Enclosure (massValue x))
    (V : Verifier E.rounding.test)
    (h : ∃ p : ℕ, Nat.Prime p ∧ Halts V.run p) : Transcendental ℚ x :=
  halting_transcendence E.rounding V h

/-! ## Advancing to strictly larger successful levels -/

def width (p j : ℕ) : ℕ := primeLevel p * 2 ^ j
def modulus (p j : ℕ) : ℕ := p ^ (2 ^ j)

def Allowed (p : ℕ) : Prop :=
  Nat.Prime p ∧ 2 ≤ primeLevel p ∧ 4 ^ primeLevel p < p

instance (p : ℕ) : Decidable (Allowed p) := by
  unfold Allowed
  infer_instance

/-- Finite when T is executable. Only p is supplied to a fixed checker. -/
def seed (T : Test) (p : ℕ) : Bool :=
  if Allowed p then T (primeLevel p) p else false

theorem seed_iff (T : Test) (p : ℕ) :
    seed T p = true ↔ Allowed p ∧ T (primeLevel p) p = true := by
  by_cases h : Allowed p <;> simp [seed, h]

def Hit (T : Test) (p j d : ℕ) : Prop :=
  0 < d ∧ d ≤ width p j ∧ T d (modulus p j) = true

/-- Only one higher level is required. The maximum level need not pass. -/
def Advance (T : Test) (p : ℕ) : Prop :=
  ∀ j d : ℕ, Hit T p j d → ∃ e : ℕ, d < e ∧ Hit T p (j+1) e

/-- A proof of this law must be installed before a true seed is a certificate. -/
def Law (T : Test) : Prop :=
  ∀ p : ℕ, Allowed p → Advance T p

theorem reach {T : Test} {p : ℕ} (start : seed T p = true)
    (step : Advance T p) (j : ℕ) :
    ∃ d : ℕ, primeLevel p + j ≤ d ∧ Hit T p j d := by
  induction j with
  | zero =>
    obtain ⟨ha, hp⟩ := (seed_iff T p).mp start
    have hl : 2 ≤ primeLevel p := ha.2.1
    refine ⟨primeLevel p, le_rfl, ?_⟩
    unfold Hit
    refine ⟨by omega, ?_, ?_⟩
    · simp [width]
    · simpa only [modulus, pow_zero, pow_one] using hp
  | succ j ih =>
    obtain ⟨d, hd, hit⟩ := ih
    obtain ⟨e, he, nextHit⟩ := step j d hit
    exact ⟨e, by omega, nextHit⟩

theorem cofinal {T : Test} {p : ℕ} (start : seed T p = true)
    (step : Advance T p) : Cofinal T := by
  intro D
  obtain ⟨d, hd, h⟩ := reach start step D
  exact ⟨d, modulus p D, by omega, h.2.2⟩

/-- Transport the result to the original search with the SAME input prime. -/
theorem same_prime {H : Harness} {G : Prop} (A : Characterizes H G)
    {p : ℕ} (start : seed H.check p = true) (step : Advance H.check p) :
    Nat.Prime p ∧ ∀ d : ℕ, HaltsTrue H.check p d := by
  have hp : Nat.Prime p := ((seed_iff H.check p).mp start).1.1
  have hg : G := A.cofinal_iff.mp (cofinal start step)
  exact ⟨hp, (A.fixed_base_iff hp.two_le).mpr hg⟩

def fromLaw {H : Harness} {G : Prop} (A : Characterizes H G)
    (law : Law H.check) : Verifier H.check where
  run := seed H.check
  sound := by
    intro p h
    have ok := (halts_iff_true (seed H.check) p).mp h
    exact same_prime A ok (law p ((seed_iff H.check p).mp ok).1)

theorem transcendental_of_advance {x : ℝ} (R : Rounding (massValue x))
    {p : ℕ} (start : seed R.test p = true) (step : Advance R.test p) :
    Transcendental ℚ x := by
  have h := same_prime (mass_characterizes R) start step
  exact over_rat ((PrimeHarness.transcendental_iff x R).mp ⟨p, h⟩)

/-! ## Propagating the finite collision bound -/

namespace Energy

abbrev Row := (d : ℕ) → ℕ → MassCode d → ℤ

/-- Count equal residues and directed adjacent residues with multiplicities.
    The integer remainder implements the cyclic last-to-first adjacency. -/
def weight (M : ℕ) (u v : ℤ) : ℕ :=
  (if (v - u) % (M : ℤ) = 0 then 1 else 0) +
  (if (v - u) % (M : ℤ) = 1 then 1 else 0)

def W (row : Row) (n M : ℕ) : ℕ :=
  ∑ a : MassCode n, ∑ b : MassCode n, weight M (row n M a) (row n M b)

def live (row : Row) (p j : ℕ) : Bool :=
  let n := width p j
  decide (W row n (modulus p j) ≤ n * Fintype.card (MassCode n))

/-- The selected stage J is fixed before a prime is supplied. -/
def run (row : Row) (J p : ℕ) : Bool :=
  if Allowed p then live row p J else false

theorem run_iff (row : Row) (J p : ℕ) :
    run row J p = true ↔ Allowed p ∧ live row p J = true := by
  by_cases h : Allowed p <;> simp [run, h]

/-- Analytic goal for one fixed prime. -/
def Persists (row : Row) (p J : ℕ) : Prop :=
  ∀ j : ℕ, J ≤ j → live row p j = true → live row p (j + 1) = true

/-- Algebraicity must force eventual failure of this row schedule.
    The block counting argument remains an explicit formal obligation. -/
def Obstruction (x : ℝ) (row : Row) (p : ℕ) : Prop :=
  IsAlgebraic ℤ x → ∃ B : ℕ, ∀ j : ℕ, B ≤ j → live row p j = false

theorem all_later {row : Row} {p J : ℕ}
    (start : live row p J = true) (step : Persists row p J) (i : ℕ) :
    live row p (J + i) = true := by
  induction i with
  | zero => exact start
  | succ i ih => exact step (J + i) (Nat.le_add_right J i) ih

theorem transcendental_of_run {x : ℝ} {row : Row} {p J : ℕ}
    (blocks : Obstruction x row p) (step : Persists row p J)
    (start : run row J p = true) :
    Nat.Prime p ∧ Transcendental ℤ x := by
  obtain ⟨ha, h⟩ := (run_iff row J p).mp start
  refine ⟨ha.1, ?_⟩
  intro halg
  obtain ⟨B, hb⟩ := blocks halg
  have ht := all_later h step B
  rw [hb (J + B) (by omega)] at ht
  cases ht

/-- For a fixed prime the collision bound and persistence imply
transcendence and supply every level of the original gap test. -/
theorem all_levels_of_run {x : ℝ} (R : Rounding (massValue x)) {p J : ℕ}
    (blocks : Obstruction x R.row p) (step : Persists R.row p J)
    (start : run R.row J p = true) :
    (Nat.Prime p ∧ ∀ d : ℕ, HaltsTrue R.test p d) ∧ Transcendental ℚ x := by
  obtain ⟨hp, ht⟩ := transcendental_of_run blocks step start
  have hall := ((mass_characterizes R).fixed_base_iff hp.two_le).mpr ht
  exact ⟨⟨hp, hall⟩, over_rat ht⟩

/-- The gate can be restricted to a single prime. Proofs are required
only for the primes and starting rows that can actually pass. -/
def verifier {x : ℝ} (R : Rounding (massValue x)) (J : ℕ) (gate : ℕ → Bool)
    (blocks : ∀ p : ℕ, gate p = true → run R.row J p = true → Obstruction x R.row p)
    (step : ∀ p : ℕ, gate p = true → run R.row J p = true → Persists R.row p J) :
    Verifier R.test where
  run p := gate p && Energy.run R.row J p
  sound := by
    intro p h
    have ok : (gate p && Energy.run R.row J p) = true :=
      (halts_iff_true (fun q => gate q && Energy.run R.row J q) p).mp h
    obtain ⟨hg, hs⟩ := Bool.and_eq_true_iff.mp ok
    exact (all_levels_of_run R (blocks p hg hs) (step p hg hs) hs).1

/-- Concrete mathematical obligations with x, p, and J as parameters. -/
def Candidate {x : ℝ} (R : Rounding (massValue x)) (p J : ℕ) : Prop :=
  Obstruction x R.row p ∧ Persists R.row p J ∧ Halts (run R.row J) p

theorem transcendental_of_candidate {x : ℝ} (R : Rounding (massValue x))
    {p J : ℕ} (h : Candidate R p J) : Transcendental ℚ x := by
  obtain ⟨blocks, step, halt⟩ := h
  exact (all_levels_of_run R blocks step ((halts_iff_true _ p).mp halt)).2

end Energy
end PrimeHarness.SinglePrimeGeneric
