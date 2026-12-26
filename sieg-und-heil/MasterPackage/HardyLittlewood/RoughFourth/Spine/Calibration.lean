import MasterPackage.HardyLittlewood.RoughFourth.Spine.Sample

/-!
# Finite calibration for the rough fourth moment

The parameter is η = 1/j. Each outcome is one set of selected primes.
Both copies of every divisor square use this same outcome, as in (117).
The prime correlation is always evaluated on the original common start.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace MasterPackage.HardyLittlewood.RoughFourth

/-- The model variables correspond to z < p ≤ √(3X). -/
def modelPrimes (j X : ℕ) : Finset ℕ :=
  (Finset.range (3 * X + 1)).filter (fun p => p.Prime ∧ X < p ^ j ∧ p ^ 2 ≤ 3 * X)

/-- The product Π(z) for the primes below the roughness cutoff. -/
def smallProduct (j X : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (X + 1)).filter (fun p => p.Prime ∧ p ^ j ≤ X),
    (1 - 1 / (p : ℝ))

/-- Probability of the exact selected subset t of s. -/
def law (s t : Finset ℕ) : ℝ :=
  (∏ p ∈ t, 1 / (p : ℝ)) * ∏ p ∈ s \ t, (1 - 1 / (p : ℝ))

def expect (s : Finset ℕ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, law s t * f t

theorem law_nonneg (s t : Finset ℕ) : 0 ≤ law s t := by
  unfold law
  apply mul_nonneg
  · exact Finset.prod_nonneg fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg p)
  · refine Finset.prod_nonneg ?_
    intro p _
    cases p with
    | zero => norm_num
    | succ p =>
      have hp : (1 : ℝ) ≤ (p.succ : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le p)
      have hp0 : 0 < (p.succ : ℝ) := lt_of_lt_of_le zero_lt_one hp
      exact sub_nonneg.mpr ((div_le_iff₀ hp0).2 (by simpa using hp))

@[simp] theorem law_sum (s : Finset ℕ) : (∑ t ∈ s.powerset, law s t) = 1 := by
  have h : (∏ p ∈ s, (1 / (p : ℝ) + (1 - 1 / (p : ℝ)))) = 1 := by
    apply Finset.prod_eq_one
    intro p _
    ring
  rw [Finset.prod_add] at h
  exact h

@[simp] theorem expect_one (s : Finset ℕ) : expect s (fun _ => 1) = 1 := by
  simp only [expect, mul_one, law_sum]

theorem expect_nonneg (s : Finset ℕ) (f : Finset ℕ → ℝ)
    (hf : ∀ t ∈ s.powerset, 0 ≤ f t) : 0 ≤ expect s f := by
  exact Finset.sum_nonneg fun t ht => mul_nonneg (law_nonneg s t) (hf t ht)

/-- The one-coordinate finite constants in (117). -/
def w (j X : ℕ) : ℝ :=
  Real.log (X : ℝ) * smallProduct j X * expect (modelPrimes j X) (U j X) - 1

def e (j X : ℕ) : ℝ :=
  1 - Real.log (X : ℝ) * smallProduct j X * expect (modelPrimes j X) (V X)

def benchA (S : ℝ) (j X : ℕ) : ℝ :=
  S * w j X ^ 2

def benchB (S : ℝ) (j X : ℕ) : ℝ :=
  S * (2 * w j X * e j X + e j X ^ 2)

theorem bench_total (S : ℝ) (j X : ℕ) :
    benchA S j X + benchB S j X = S * (w j X + e j X) ^ 2 :=
  energy_benchmark_total S (w j X) (e j X)

def primeLog (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) else 0

def logMean (h X : ℕ) : ℝ :=
  (∑ n ∈ Finset.Ioc X (2 * X), primeLog n * primeLog (n + h)) / (X : ℝ)

def pairError (h : ℕ) (S : ℝ) (X : ℕ) : ℝ :=
  logMean h X - S

/-- Finite fourth moment after the common deletions, centered at its own benchmark. -/
def centered (h : ℕ) (S : ℝ) (j X : ℕ) : ℝ :=
  doubleEnergy X (benchA S j X) (benchB S j X) (A0 h j X) (B0 h j X) -
    benchA S j X * benchB S j X

end MasterPackage.HardyLittlewood.RoughFourth
