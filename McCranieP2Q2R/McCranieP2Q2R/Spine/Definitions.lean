import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! McCranie P2Q2R. Definitions (65)–(68) in the B-Tier register.
The proper-divisor predicate is written out so this package needs only Mathlib.
-/

set_option autoImplicit false

namespace McCranieP2Q2R

def N (p q : ℕ) : ℕ := p ^ 2 * q ^ 2
def S (p q : ℕ) : ℕ := (p ^ 2 + p + 1) * (q ^ 2 + q + 1)
def E (p q : ℕ) : ℕ := S p q - N p q
def F (p q : ℕ) : ℕ := S p q - 1
def H (p q : ℕ) : ℕ := N p q * F p q + E p q

/-- The arithmetic domain of the sole external proposition. -/
structure Admissible (p q : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  five : 5 ≤ p
  lt : p < q
  cop : Nat.Coprime (N p q) (S p q)

/-- (66). The range bound is redundant by the size condition. -/
def candidates (p q : ℕ) : Finset ℕ :=
  (Finset.range (N p q + 1)).filter fun d =>
    0 < d ∧ d ∣ H p q ∧ d + 3 * E p q ≤ N p q ∧
    Nat.ModEq (2 * E p q) (d + E p q) (N p q)

/-- Index recovered from a divisor. -/
def K (p q d : ℕ) : ℕ := (N p q - d) / E p q

/-- (67). Both divisions are exact on candidates of an admissible pair. -/
def R (p q d : ℕ) : ℕ := (H p q / d - F p q) / E p q

/-- Divisor recovered from the index. -/
def D (p q k : ℕ) : ℕ := N p q - k * E p q

/-- (68). An ordinary proposition, used only through an explicit argument. -/
def CX_P2Q2R_DIVISOR_COMPOSITE : Prop :=
  ∀ p q : ℕ, Admissible p q → ∀ d ∈ candidates p q,
    Nat.Coprime (R p q d) (N p q) →
      ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ R p q d = a * b

/-- Same body as HyperperfectNumber.IsHyperperfect in Formal Conjectures. -/
def IsHyperperfect (k n : ℕ) : Prop :=
  0 < k ∧ 1 < n ∧ n = 1 + k * ((∑ d ∈ n.properDivisors, d) - 1)

/-- The target for this shape. No relative position of r is prescribed. -/
def P2Q2R_EXCLUSION : Prop :=
  ∀ k p q r : ℕ, Odd k → 1 < k → p.Prime → q.Prime → r.Prime →
    p < q → p ≠ r → q ≠ r → ¬ IsHyperperfect k (p ^ 2 * q ^ 2 * r)

/-- (70) written without subtraction. -/
def Balance (p q k r : ℕ) : Prop :=
  N p q * r = 1 + k * (E p q * r + F p q)

/-- Exact equations used in the two directions of reconstruction. -/
structure FactorData (p q d k r : ℕ) : Prop where
  pos : 0 < d
  splitN : d + k * E p q = N p q
  splitR : d * r = k * F p q + 1

variable {p q d : ℕ}

theorem mem_candidates :
    d ∈ candidates p q ↔
      0 < d ∧ d ∣ H p q ∧ d + 3 * E p q ≤ N p q ∧
        Nat.ModEq (2 * E p q) (d + E p q) (N p q) := by
  rw [candidates, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hs := h.2.2.1
  omega

theorem S_expand (p q : ℕ) :
    S p q = N p q + ((p + 1) * q ^ 2 + (p ^ 2 + p + 1) * (q + 1)) := by
  unfold S N
  ring

theorem N_le_S (p q : ℕ) : N p q ≤ S p q := by
  rw [S_expand]
  exact Nat.le_add_right _ _

theorem E_expand (p q : ℕ) :
    E p q = (p + 1) * q ^ 2 + (p ^ 2 + p + 1) * (q + 1) := by
  rw [E, S_expand, Nat.add_sub_cancel_left]

theorem E_large (p q : ℕ) : p * q ^ 2 < E p q := by
  rw [E_expand, add_mul, one_mul]
  have h : 0 < (p ^ 2 + p + 1) * (q + 1) := by positivity
  omega

theorem E_pos (p q : ℕ) : 0 < E p q :=
  lt_of_le_of_lt (Nat.zero_le _) (E_large p q)

theorem N_lt_mul_E (hp : 0 < p) (q : ℕ) : N p q < p * E p q := by
  calc
    N p q = p * (p * q ^ 2) := by unfold N; ring
    _ < p * E p q := Nat.mul_lt_mul_of_pos_left (E_large p q) hp

theorem N_le_F (p q : ℕ) : N p q ≤ F p q := by
  have he := E_pos p q
  unfold E at he
  unfold F
  omega

theorem S_mul (p q r : ℕ) :
    S p q * (r + 1) = E p q * r + F p q + 1 + N p q * r := by
  have he : E p q + N p q = S p q := Nat.sub_add_cancel (N_le_S p q)
  have hs : 1 ≤ S p q := by
    unfold S
    exact Nat.mul_pos (by omega) (by omega)
  have hf : F p q + 1 = S p q := Nat.sub_add_cancel hs
  calc
    S p q * (r + 1) = (E p q + N p q) * r + (F p q + 1) := by
      rw [he, hf] <;> ring
    _ = _ := by ring

end McCranieP2Q2R
