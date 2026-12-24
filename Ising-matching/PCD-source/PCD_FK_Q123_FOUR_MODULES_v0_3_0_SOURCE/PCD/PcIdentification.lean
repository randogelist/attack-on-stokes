import PCD.PcNumerics

/-!
# 4. FK physical identification: p_c_inf = p_c_theo

The mathematical proof uses the known sharp-transition principle for q>=1.
Its two asymptotic finite-volume consequences appear here as EXPLICIT
hypotheses; the present Lean source does not formalize the physical theorem.
No assertion is made that the cross-branch pQ1/pQ2/pQ3 values equal pcInf.
-/

namespace PCD.FK

noncomputable section

/-- Exact selected diagonal probability level. -/
def diagonalTarget (R : ℕ) : ℝ := 1 / ((R : ℝ) + 1)

/-- Abstract non-numerical finite-root squeeze. The two asymptotic premises
are exactly where classical FK sharpness and supercritical percolation enter. -/
theorem diagonal_limit
    (W : ℕ → ℝ → ℝ) (roots : ℕ → ℝ) (pc : ℝ)
    (hmono : ∀ R : ℕ, Monotone (W R))
    (hroot : ∀ R : ℕ, W R (roots R) = diagonalTarget R)
    (hbelow : ∀ a : ℝ, a < pc →
      ∃ N : ℕ, ∀ R : ℕ, N ≤ R → W R a < diagonalTarget R)
    (habove : ∀ b : ℝ, pc < b →
      ∃ N : ℕ, ∀ R : ℕ, N ≤ R → diagonalTarget R < W R b) :
    SequenceLimit roots pc := by
  intro ε hε
  obtain ⟨Nlo, hNlo⟩ := hbelow (pc - ε) (by linarith)
  obtain ⟨Nhi, hNhi⟩ := habove (pc + ε) (by linarith)
  refine ⟨max Nlo Nhi, ?_⟩
  intro R hR
  have hlo : W R (pc - ε) < diagonalTarget R :=
    hNlo R (le_trans (Nat.le_max_left Nlo Nhi) hR)
  have hhi : diagonalTarget R < W R (pc + ε) :=
    hNhi R (le_trans (Nat.le_max_right Nlo Nhi) hR)
  have hrlo : pc - ε < roots R := by
    by_contra hn
    have hle : roots R ≤ pc - ε := le_of_not_gt hn
    have hW : W R (roots R) ≤ W R (pc - ε) := (hmono R) hle
    rw [hroot R] at hW
    exact (not_lt_of_ge hW) hlo
  have hrhi : roots R < pc + ε := by
    by_contra hn
    have hle : pc + ε ≤ roots R := le_of_not_gt hn
    have hW : W R (pc + ε) ≤ W R (roots R) := (hmono R) hle
    rw [hroot R] at hW
    exact (not_lt_of_ge hW) hhi
  rw [abs_lt]
  constructor <;> linarith

/-- Central identification, assuming the finite-volume FK consequences.
Here I.theta must be the actual infinite wired cluster probability;
W must be the actual finite wired one-arm probability; and finite roots must
be roots of its selected exact polynomial equation.
The hypotheses are NOT filled by fabricated analytic square-loop premises. -/
theorem pcInf_eq_pcTheo
    (I : InfiniteFK) (vRoots : ℕ → ℕ → ℕ → ℝ)
    (W : ℕ → ℕ → ℕ → ℝ → ℝ) (d q : ℕ)
    (hmono : ∀ R : ℕ, Monotone (W d q R))
    (hroot : ∀ R : ℕ,
       W d q R (finiteRootProbability vRoots d q R) = diagonalTarget R)
    (hbelow : ∀ a : ℝ, a < pcInf I d q →
      ∃ N : ℕ, ∀ R : ℕ, N ≤ R → W d q R a < diagonalTarget R)
    (habove : ∀ b : ℝ, pcInf I d q < b →
      ∃ N : ℕ, ∀ R : ℕ, N ≤ R → diagonalTarget R < W d q R b) :
    pcInf I d q = pcTheo vRoots d q := by
  have hlim : SequenceLimit (finiteRootProbability vRoots d q)
      (pcInf I d q) :=
    diagonal_limit (W d q) (finiteRootProbability vRoots d q)
      (pcInf I d q) hmono hroot hbelow habove
  exact (pcTheo_eq_of_limit vRoots d q (pcInf I d q) hlim).symm

/-- Same bridge expressed with the actual finite configuration sums in PcInf.
The FiniteFK input must be instantiated by wired nearest-neighbor Z^d boxes;
the accompanying monotonicity and eventual inequalities still require FK
sharpness theory. This statement is stronger as an interface, not as a claim
that the physical mathematical inputs have already been formalized. -/
theorem pcInf_eq_pcTheo_from_FKBox {α : Type*}
    (I : InfiniteFK) (B : FiniteFK α)
    (vRoots : ℕ → ℕ → ℕ → ℝ) (d q : ℕ)
    (hmono : ∀ R : ℕ, Monotone (oneArm B d R q))
    (hroot : ∀ R : ℕ,
      oneArm B d R q (finiteRootProbability vRoots d q R) =
        diagonalTarget R)
    (hbelow : ∀ a : ℝ, a < pcInf I d q →
      ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
        oneArm B d R q a < diagonalTarget R)
    (habove : ∀ b : ℝ, pcInf I d q < b →
      ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
        diagonalTarget R < oneArm B d R q b) :
    pcInf I d q = pcTheo vRoots d q := by
  exact pcInf_eq_pcTheo I vRoots
    (fun d q R p => oneArm B d R q p) d q
    hmono hroot hbelow habove

/-- Direct q=1,2,3 range form of the same theorem.
No proof uses dimensions being a fitted table: d is symbolic. -/
theorem grid_pcInf_eq_pcTheo
    (I : InfiniteFK) (vRoots : ℕ → ℕ → ℕ → ℝ)
    (W : ℕ → ℕ → ℕ → ℝ → ℝ)
    (hmono : ∀ d q R : ℕ, 3 ≤ d → d ≤ 11 → 1 ≤ q → q ≤ 3 →
      Monotone (W d q R))
    (hroot : ∀ d q R : ℕ, 3 ≤ d → d ≤ 11 → 1 ≤ q → q ≤ 3 →
      W d q R (finiteRootProbability vRoots d q R) = diagonalTarget R)
    (hbelow : ∀ d q : ℕ, 3 ≤ d → d ≤ 11 → 1 ≤ q → q ≤ 3 →
      ∀ a : ℝ, a < pcInf I d q →
      ∃ N : ℕ, ∀ R : ℕ, N ≤ R → W d q R a < diagonalTarget R)
    (habove : ∀ d q : ℕ, 3 ≤ d → d ≤ 11 → 1 ≤ q → q ≤ 3 →
      ∀ b : ℝ, pcInf I d q < b →
      ∃ N : ℕ, ∀ R : ℕ, N ≤ R → diagonalTarget R < W d q R b)
    (d q : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11)
    (hq1 : 1 ≤ q) (hq3 : q ≤ 3) :
    pcInf I d q = pcTheo vRoots d q := by
  exact pcInf_eq_pcTheo I vRoots W d q
    (fun R => hmono d q R hd3 hd11 hq1 hq3)
    (fun R => hroot d q R hd3 hd11 hq1 hq3)
    (hbelow d q hd3 hd11 hq1 hq3)
    (habove d q hd3 hd11 hq1 hq3)

end
end PCD.FK
