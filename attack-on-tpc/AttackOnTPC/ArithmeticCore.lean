import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section

namespace AttackOnTPC

/-! Shared exact arithmetic endpoint types and diagonal GP/GGH receivers.
Separated from the analytic construction so they can be checked independently. -/

def TwinAt (n : ℕ) : Prop := n.Prime ∧ (n + 2).Prime

/-- Literal cofinal formulation of the twin prime conjecture. -/
def TwinPrimeConjecture : Prop :=
  ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧ TwinAt n

def gramDiagonal (n : ℕ) : ℝ := by
  classical
  exact if TwinAt n then 1 else 0

def gpDiagonal (n : ℕ) : ℝ := gramDiagonal n / 2

/-- Diagonal-coordinate version of the arithmetic GGH tail saturation. -/
def GGHTailSaturation : Prop :=
  ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧ gramDiagonal n = 1

/-- Coordinate GP floor. The binary diagonal upgrades any positive floor
to the exact saturation value 1/2. -/
def GPTailFloor : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧ c ≤ gpDiagonal n

theorem TPC_IFF_GGH_TAIL_SATURATION :
    TwinPrimeConjecture ↔ GGHTailSaturation := by
  classical
  constructor
  · intro h R
    obtain ⟨n, hn, ht⟩ := h R
    exact ⟨n, hn, by simp [gramDiagonal, ht]⟩
  · intro h R
    obtain ⟨n, hn, hg⟩ := h R
    refine ⟨n, hn, ?_⟩
    by_contra ht
    simp [gramDiagonal, ht] at hg

theorem TPC_IFF_GP_TAIL_FLOOR :
    TwinPrimeConjecture ↔ GPTailFloor := by
  classical
  constructor
  · intro h
    refine ⟨1 / 2, by norm_num, ?_⟩
    intro R
    obtain ⟨n, hn, ht⟩ := h R
    exact ⟨n, hn, by simp [gpDiagonal, gramDiagonal, ht]⟩
  · rintro ⟨c, hc, h⟩ R
    obtain ⟨n, hn, hg⟩ := h R
    refine ⟨n, hn, ?_⟩
    by_contra ht
    have hc0 : c ≤ 0 := by
      simpa [gpDiagonal, gramDiagonal, ht] using hg
    exact (not_le_of_gt hc) hc0

end AttackOnTPC
