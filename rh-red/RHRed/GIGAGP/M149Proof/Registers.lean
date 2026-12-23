import RHRed.GIGAGP.M149Proof.Progress
import RHRed.GIGAGP.M149Proof.Program

/-!
Physical entry configurations for the register operations. Each entry takes
two counts of explicit exterior blanks. A route is an actual finite run,
with no prescribed representation of unvisited blank cells at the end.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace GPArithmetic.M149.Machine

abbrev Stage := ℕ → ℕ → Config

def Route (a b : Stage) : Prop :=
  ∀ l z, ∃ t l' z', run t (a l z) = b l' z'

theorem Route.trans {a b c : Stage} (ab : Route a b) (bc : Route b c) : Route a c := by
  intro l z
  obtain ⟨u, l₁, z₁, hu⟩ := ab l z
  obtain ⟨v, l₂, z₂, hv⟩ := bc l₁ z₁
  exact ⟨u + v, l₂, z₂, by rw [run_add, hu, hv]⟩

theorem Route.refl (a : Stage) : Route a a := fun l z => ⟨0, l, z, rfl⟩

/-- Runs in order of increasing distance from the active run.
The entries of a side list are physical lengths, including the marker. -/
def side : List ℕ → ℕ → List Bool
  | [], p => bits false p []
  | v :: vs, p => false :: bits true v (side vs p)

def fromLeft (s : State) (before : List ℕ) (v : ℕ) (after : List ℕ) : Stage :=
  fun l z => atState s (side before l) (bits true (v + 1) (side after z))

def fromRight (s : State) (before : List ℕ) (v : ℕ) (after : List ℕ) : Stage :=
  fun l z => atState s (bits true v (side before l)) (true :: side after z)

def distribute (q r x h n p : ℕ) : Stage :=
  fromLeft 0 [h+1, 1, 1, x+1, r+1] n [q, p+1]

def selectPass (q r x n : ℕ) : Stage :=
  fromLeft 40 [] r [x+1, 1, 1, n+1, 1, q, n+1]

def doubling (q y h n p : ℕ) : Stage :=
  fromRight 7 [1, y+1, 2, 1] h [n+1, q, p+1]

def makeCount (q r x y a n p : ℕ) : Stage :=
  fromRight 8 [q, n+1, 1, a+1, y+1, x+1, r+1] p []

def adding (q r x y a h n p : ℕ) : Stage :=
  fromRight 16 [h+1, a+1, y+1, x+1, r+1] n [q, p+1]

def restoring (q r x y a h n p : ℕ) : Stage :=
  fromRight 13 [a+1, y+1, x+1, r+1] h [n+1, q, p+1]

def candidate (q r x y a n p : ℕ) : Stage :=
  fromLeft 79 [y+1, x+1, r+1] a [1, n+1, q, p+1]

def primeTest (q r x y a n p : ℕ) : Stage :=
  fromLeft 23 [q, n+1, 1, a+1, y+1, x+1, r+1] p []

def powering (q r x y a h n p : ℕ) : Stage :=
  fromRight 54 [y+1, x+1, r+1] a [h+1, n+1, q, p+1, 1]

def multiplying (q r x y a h n p d : ℕ) : Stage :=
  fromLeft 42 [r+1] x [y+1, a+1, h+1, n+1, q, p+1, d+1]

def transferProduct (q r x y a h n p d : ℕ) : Stage :=
  fromRight 4 [p+1, q, n+1, h+1, a+1, y+1, x+1, r+1] d []

def passEnd (q r x y n : ℕ) : Stage :=
  fromLeft 135 [x+1, r+1] y [1, 1, n+1, q, 1]

theorem distribute_prep (q n l z : ℕ) :
    distribute q 4 1 0 n 0 (l + 1) z = prep q n l z := by rfl

theorem passEnd_flag (q x y n l z : ℕ) :
    passEnd q 0 x (y + 1) n l z = flag x y l (pairRight q n z) := by rfl

/-- Small physical transitions still needed to run one complete pass.
Every field specifies exact packed states and unary words by the definitions
above. No field assumes primality of a composite or an analytic bound. -/
structure Microcode (q : ℕ) : Prop where
  prepMore : ∀ r x h n p, Route (distribute q r x h (n+1) p)
    (distribute q r x (h+1) n (p+1))
  prepDone : ∀ r x n, Route (distribute q r x n 0 n) (selectPass q r x n)
  ordinary : ∀ r x n, Route (selectPass q (r+1) x n) (restoring q r x 0 0 n 0 (n+q))
  finalPass : ∀ x n, Route (selectPass q 0 x n) (doubling q (x+1) n 0 n)
  doubleMore : ∀ y h n p, Route (doubling q y (h+1) n p) (doubling q y h (n+1) (p+1))
  doubleDone : ∀ y n p, Route (doubling q y 0 n p) (makeCount q 0 1 y 0 n p)
  restoreMore : ∀ r x y a h n p, Route (restoring q r x y a (h+1) n p)
    (restoring q r x y a h (n+1) p)
  restoreDone : ∀ r x y a n p, Route (restoring q r x y a 0 n p)
    (makeCount q r x y a n p)
  makeMore : ∀ r x y a n p, Route (makeCount q r x y a n (p+1)) (adding q r x y a 0 n p)
  makeDone : ∀ r x y a n, Route (makeCount q r x y a n 0) (candidate q r x y a n 0)
  addMore : ∀ r x y a h n p, Route (adding q r x y a h (n+1) p)
    (adding q r x y (a+1) (h+1) n p)
  addDone : ∀ r x y a h p, Route (adding q r x y a h 0 p) (restoring q r x y a h 0 p)
  advanceCandidate : ∀ r x y a n p, 0 < n → Route (candidate q r x y (a+1) n p)
    (primeTest q r x y a n (p+q))
  testPrime : ∀ r x y a n p, 0 < n → 2 ≤ p → Nat.Prime (p+1) →
    Route (primeTest q r x y a n p) (powering q r x y a 0 n p)
  testComposite : ∀ r x y a n p, 0 < n → 2 ≤ p → ¬ Nat.Prime (p+1) →
    Route (primeTest q r x y a n p) (candidate q r x y a n p)
  powerMore : ∀ r x y a h n p, Route (powering q r x y (a+1) h n p)
    (multiplying q r x y a (h+1) n p 0)
  powerDone : ∀ r x y h n p, Route (powering q r x y 0 h n p)
    (candidate q r x y h n p)
  multiplyMore : ∀ r x y a h n p d, 0 < n → Route (multiplying q r (x+1) y a h n p d)
    (multiplying q r x y a h n p (d+(p+1)))
  multiplyDone : ∀ r y a h n p d, Route (multiplying q r 0 y a h n p d)
    (transferProduct q r 0 y a h n p d)
  productMore : ∀ r x y a h n p d, Route (transferProduct q r x y a h n p (d+1))
    (transferProduct q r (x+1) y a h n p d)
  productDone : ∀ r x y a h n p, Route (transferProduct q r x y a h n p 0)
    (powering q r x y a h n p)
  endPass : ∀ r x y n p, Route (candidate q r x y 0 n p) (passEnd q r x y n)
  repeatPass : ∀ r x n, Route (passEnd q r x 0 n) (distribute q r x 0 n 0)

namespace Microcode

variable {q : ℕ} (m : Microcode q)
include m

theorem prepare (r x n : ℕ) :
    Route (distribute q r x 0 n 0) (selectPass q r x n) := by
  have move (t k : ℕ) :
      Route (distribute q r x k t k) (selectPass q r x (k+t)) := by
    induction t generalizing k with
    | zero => exact m.prepDone r x k
    | succ t ih =>
      rw [show k + (t+1) = k+1+t by omega]
      exact (m.prepMore _ _ _ _ _).trans (ih (k+1))
  simpa only [Nat.zero_add] using move n 0

theorem twice (y h n p : ℕ) :
    Route (doubling q y h n p) (makeCount q 0 1 y 0 (n+h) (p+h)) := by
  induction h generalizing n p with
  | zero => exact m.doubleDone _ _ _
  | succ h ih =>
    rw [show n+(h+1)=n+1+h by omega, show p+(h+1)=p+1+h by omega]
    exact (m.doubleMore _ _ _ _).trans (ih (n+1) (p+1))

theorem restore (r x y a h n p : ℕ) :
    Route (restoring q r x y a h n p) (makeCount q r x y a (n+h) p) := by
  induction h generalizing n with
  | zero => exact m.restoreDone _ _ _ _ _ _
  | succ h ih =>
    rw [show n+(h+1)=n+1+h by omega]
    exact (m.restoreMore _ _ _ _ _ _ _).trans (ih (n+1))

theorem add (r x y a h n p : ℕ) :
    Route (adding q r x y a h n p) (makeCount q r x y (a+n) (h+n) p) := by
  induction n generalizing a h with
  | zero =>
    refine (m.addDone r x y a h p).trans ?_
    simpa only [Nat.zero_add, Nat.add_zero] using m.restore r x y a h 0 p
  | succ n ih =>
    rw [show a+(n+1)=a+1+n by omega, show h+(n+1)=h+1+n by omega]
    exact (m.addMore _ _ _ _ _ _ _).trans (ih (a+1) (h+1))

theorem make (r x y a n p : ℕ) :
    Route (makeCount q r x y a n p) (candidate q r x y (a+n*p) n 0) := by
  induction p generalizing a with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero] using m.makeDone r x y a n
  | succ p ih =>
    refine (m.makeMore r x y a n p).trans ((m.add r x y a 0 n p).trans ?_)
    rw [Nat.zero_add, Nat.mul_succ, show a+(n*p+n)=a+n+n*p by omega]
    exact ih (a+n)

theorem product (r x y a h n p d : ℕ) :
    Route (transferProduct q r x y a h n p d) (powering q r (x+d) y a h n p) := by
  induction d generalizing x with
  | zero => exact m.productDone _ _ _ _ _ _ _
  | succ d ih =>
    rw [show x+(d+1)=x+1+d by omega]
    exact (m.productMore _ _ _ _ _ _ _ _).trans (ih (x+1))

theorem multiply (r x y a h n p d : ℕ) (hn : 0 < n) :
    Route (multiplying q r x y a h n p d)
      (powering q r (d+x*(p+1)) y a h n p) := by
  induction x generalizing d with
  | zero =>
    refine (m.multiplyDone _ _ _ _ _ _ _).trans ?_
    simpa only [Nat.zero_add, Nat.zero_mul, Nat.add_zero] using m.product r 0 y a h n p d
  | succ x ih =>
    refine (m.multiplyMore _ _ _ _ _ _ _ _ hn).trans ?_
    rw [Nat.succ_mul, show d+(x*(p+1)+(p+1))=d+(p+1)+x*(p+1) by omega]
    exact ih _

theorem power (r x y a h n p : ℕ) (hn : 0 < n) :
    Route (powering q r x y a h n p)
      (candidate q r (Program.power (p+1) x a) y (h+a) n p) := by
  rw [Program.power_eq]
  induction a generalizing x h with
  | zero => simpa only [pow_zero, Nat.mul_one, Nat.add_zero] using m.powerDone r x y h n p
  | succ a ih =>
    refine (m.powerMore _ _ _ _ _ _ _).trans ((m.multiply r x y a (h+1) n p 0 hn).trans ?_)
    rw [Nat.zero_add, pow_succ', ← Nat.mul_assoc, show h+(a+1)=h+1+a by omega]
    exact ih _ _

theorem sweep (hq : 2 ≤ q) (r x y n T : ℕ) (hn : T > 0 → 0 < n) :
    Route (candidate q r x y T n 0)
      (passEnd q r (Program.candidates q T x T) y n) := by
  let c (k : ℕ) := candidate q r (Program.candidates q T x k) y (T-k) n (q*k)
  have go (k : ℕ) (hk : k ≤ T) : Route (c 0) (c k) := by
    induction k with
    | zero => exact Route.refl _
    | succ k ih =>
      refine (ih (by omega)).trans ?_
      dsimp only [c]
      have hN := hn (by omega)
      have hP : 2 ≤ q*k+q := by omega
      rw [show T-k = T-(k+1)+1 by omega, Nat.mul_succ]
      refine (m.advanceCandidate _ _ _ _ _ _ hN).trans ?_
      simp only [Program.candidates, Nat.mul_succ, ← Nat.prime_def_minFac]
      by_cases hp : Nat.Prime (q*k+q+1)
      · rw [if_pos hp]
        refine (m.testPrime _ _ _ _ _ _ hN hP hp).trans ?_
        simpa only [Nat.zero_add] using
          m.power r (Program.candidates q T x k) y (T-(k+1)) 0 n (q*k+q) hN
      · rw [if_neg hp]
        exact m.testComposite _ _ _ _ _ _ hN hP hp
  have h := go T le_rfl
  dsimp only [c] at h
  simp only [Nat.sub_zero, Nat.sub_self, Nat.mul_zero, Program.candidates] at h
  exact h.trans (m.endPass _ _ _ _ _)

theorem firstFour (hq : 2 ≤ q) (n : ℕ) :
    Route (distribute q 4 1 0 n 0) (distribute q 0 (Program.ordinary q n 4) 0 n 0) := by
  have go (k : ℕ) (hk : k ≤ 4) :
      Route (distribute q 4 1 0 n 0)
        (distribute q (4-k) (Program.ordinary q n k) 0 n 0) := by
    induction k with
    | zero => exact Route.refl _
    | succ k ih =>
      let x := Program.ordinary q n k
      let r := 4-(k+1)
      have he : 4-k = r+1 := by dsimp [r]; omega
      refine (ih (by omega)).trans ?_
      rw [he, Program.ordinary]
      refine (m.prepare (r+1) x n).trans ((m.ordinary r x n).trans ?_)
      refine (m.restore r x 0 0 n 0 (n+q)).trans ?_
      rw [Nat.zero_add]
      refine (m.make r x 0 0 n (n+q)).trans ?_
      rw [Nat.zero_add]
      refine (m.sweep hq r x 0 n (n*(n+q)) ?_).trans (m.repeatPass _ _ _)
      intro ht
      by_contra hn
      rw [show n = 0 by omega, Nat.zero_mul] at ht
      exact Nat.lt_irrefl _ ht
  exact go 4 le_rfl

theorem five_passes (hq : 2 ≤ q) (n : ℕ) :
    Route (distribute q 4 1 0 n 0) (passEnd q 0 (A q n) (B q n + 1) n) := by
  refine (m.firstFour hq n).trans ?_
  rw [Program.ordinary_eq]
  refine (m.prepare 0 (B q n) n).trans ((m.finalPass _ _).trans ?_)
  refine (m.twice (B q n + 1) n 0 n).trans ?_
  rw [Nat.zero_add]
  refine (m.make 0 1 (B q n + 1) 0 n (n+n)).trans ?_
  rw [Nat.zero_add, show n*(n+n) = 2*n^2 by ring]
  have hs : 2*n^2 > 0 → 0 < n := by
    intro ht
    by_contra hn
    simp [show n = 0 by omega] at ht
  have h := m.sweep hq 0 1 (B q n + 1) n (2*n^2) hs
  rw [Program.pass_eq, Nat.one_mul] at h
  exact h

theorem pass_run (n p z : ℕ) (h : Admissible q n) :
    ∃ t p' z', run t (prep q n p z) = flag (A q n) (B q n) p' (pairRight q n z') := by
  obtain ⟨t, p', z', ht⟩ := m.five_passes h.1 n (p+1) z
  rw [distribute_prep, passEnd_flag] at ht
  exact ⟨t, p', z', ht⟩

#print axioms pass_run
end Microcode
end GPArithmetic.M149.Machine
