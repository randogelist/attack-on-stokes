import AlgebraicNormality.Spine.Definitions

/-! Digit words, the grid of sample sizes, and the sole arithmetic input. -/
noncomputable section
namespace AlgebraicNormality.Analytic
open Filter Finset Topology NormalNumber
set_option autoImplicit false

def mean (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range N, f i) / (N : ℝ)

def blockAvg (r m : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  mean m (fun j => f (i + r * j))

def horizon (b r m : ℕ) : ℕ := (b ^ r) ^ m

abbrev Word (b r : ℕ) := Fin r → Fin b

def digits {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (k i : ℕ) : Word b k :=
  fun j => ⟨digitSeq b x (i + j.val), by unfold digitSeq; exact Nat.mod_lt _ (by omega)⟩

def blocks {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (r m i : ℕ) : Fin m → Word b r :=
  fun j => digits hb x r (i + r * j.val)

/-- At most polynomial multiplicity off a set of density zero (BX08).
The kept positions may depend on the scale, but not on the word. -/
def Trimmed {b : ℕ} (hb : 2 ≤ b) (x : ℝ) : Prop :=
  ∃ (C E : ℕ) (keep : ℕ → Finset ℕ),
    (∀ k, keep k ⊆ range (b ^ k)) ∧
    Tendsto (fun k => (((range (b ^ k) \ keep k).card : ℝ) / ↑(b ^ k)))
      atTop (𝓝 0) ∧
    ∀ᶠ k in atTop, ∀ w : Word b k,
      ((keep k).filter (fun i => digits hb x k i = w)).card ≤ C * k ^ E

def successor (b p : ℕ) : ℕ :=
  let phi := ∑ j ∈ range p, b ^ j
  Nat.minFac (phi / Nat.gcd p (b - 1))

def primeRoot (b q : ℕ) : Prop :=
  q.Prime ∧ Odd q ∧ ¬ ∃ p : ℕ, p.Prime ∧ Odd p ∧ successor b p = q

open scoped Classical in
def roots (b B k : ℕ) : Finset ℕ :=
  (Finset.Icc (k ^ B) (2 * k ^ B)).filter (primeRoot b)

theorem roots_bounds {b B k q : ℕ} (h : q ∈ roots b B k) :
    k ^ B ≤ q ∧ q ≤ 2 * k ^ B := by
  classical
  exact mem_Icc.mp (mem_filter.mp h).1

end AlgebraicNormality.Analytic
end
