import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# Universal factorial separation

An irrational real has arbitrarily large factorial multiples whose
distance from every integer is strictly greater than `1 / (k + 2)`.
Conversely, an eventual tail within this distance of the integers
already fixes a rational denominator at the first index of that tail.

PREPARED_SOURCE: this module has not been natively elaborated. It has no
zeta-specific hypothesis or arithmetic cofinality proof.
-/

set_option autoImplicit false

namespace AttackOnZeta.FactorialSeparation

/-- Every factorial multiple on this tail has an integer approximation
within the threshold that forces the factorial recurrence to lock. -/
def TailSmall (x : ℝ) (K : ℕ) : Prop :=
  ∀ k : ℕ, K ≤ k → ∃ b : ℤ,
    |(k.factorial : ℝ) * x - (b : ℝ)| ≤ 1 / ((k : ℝ) + 2)

/-- Separation is required cofinally, rather than at one finite index. -/
def CofinalFactorialSeparation (x : ℝ) : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
    ∀ z : ℤ, 1 / ((k : ℝ) + 2) <
      |(k.factorial : ℝ) * x - (z : ℝ)|

private theorem lockStep (x : ℝ) (b : ℕ → ℤ) (k : ℕ)
    (hk : |(k.factorial : ℝ) * x - (b k : ℝ)| ≤
      1 / ((k : ℝ) + 2))
    (hk1 : |((k + 1).factorial : ℝ) * x - (b (k + 1) : ℝ)| ≤
      1 / (((k + 1 : ℕ) : ℝ) + 2)) :
    b (k + 1) = ((k : ℤ) + 1) * b k := by
  have h2 : 0 < (k : ℝ) + 2 := by positivity
  have h3 : 0 < (k : ℝ) + 3 := by positivity
  have ha : |((k : ℝ) + 1) *
      ((k.factorial : ℝ) * x - (b k : ℝ))| ≤
      ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)]
    simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (k : ℝ) + 1)
  have hb : |((k + 1).factorial : ℝ) * x - (b (k + 1) : ℝ)| ≤
      1 / ((k : ℝ) + 3) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc,
      show (1 : ℝ) + 2 = 3 by norm_num] using hk1
  have hsum : ((k : ℝ) + 1) / ((k : ℝ) + 2) +
      1 / ((k : ℝ) + 3) < 1 := by
    have he : ((k : ℝ) + 1) / ((k : ℝ) + 2) +
        1 / ((k : ℝ) + 3) =
        1 - 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
      field_simp [h2.ne', h3.ne'] <;> ring
    rw [he]
    exact sub_lt_self 1 (one_div_pos.mpr (mul_pos h2 h3))
  let d : ℤ := b (k + 1) - ((k : ℤ) + 1) * b k
  have hd : (d : ℝ) =
      ((k : ℝ) + 1) * ((k.factorial : ℝ) * x - (b k : ℝ)) -
      (((k + 1).factorial : ℝ) * x - (b (k + 1) : ℝ)) := by
    dsimp [d]
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hla := (abs_le.mp ha).1
  have hua := (abs_le.mp ha).2
  have hlb := (abs_le.mp hb).1
  have hub := (abs_le.mp hb).2
  have hlo : (-1 : ℝ) < (d : ℝ) := by linarith
  have hhi : (d : ℝ) < 1 := by linarith
  have hli : (-1 : ℤ) < d := by exact_mod_cast hlo
  have hri : d < (1 : ℤ) := by exact_mod_cast hhi
  have hd0 : d = 0 := by omega
  exact sub_eq_zero.mp hd0

/-- With explicit integer witnesses, the tail fixes the rational readout
at its starting index. No nearest-integer choice API is required. -/
theorem factorialRational_of_tailWitnesses
    (x : ℝ) (K : ℕ) (b : ℕ → ℤ)
    (h : ∀ k : ℕ, K ≤ k →
      |(k.factorial : ℝ) * x - (b k : ℝ)| ≤ 1 / ((k : ℝ) + 2)) :
    x = (b K : ℝ) / (K.factorial : ℝ) := by
  let u : ℕ → ℝ := fun k => (b k : ℝ) / (k.factorial : ℝ)
  have hstep : ∀ k : ℕ, K ≤ k → u (k + 1) = u k := by
    intro k hk
    have hb := lockStep x b k (h k hk) (h (k + 1) (by omega))
    have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hkpos : 0 < (k : ℝ) + 1 := by positivity
    dsimp [u]
    rw [hb, Nat.factorial_succ]
    push_cast
    field_simp [hf.ne', hkpos.ne'] <;> ring
  have hconst : ∀ j : ℕ, u (K + j) = u K := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.add_succ, hstep (K + j) (by omega), ih]
  have hconst' : ∀ k : ℕ, K ≤ k → u k = u K := by
    intro k hk
    have he : K + (k - K) = k := by omega
    simpa only [he] using hconst (k - K)
  have hbounded : ∀ k : ℕ, K ≤ k →
      ((k : ℝ) + 2) * |x - u K| ≤ 1 := by
    intro k hk
    have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hf1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos k)
    have he : (k.factorial : ℝ) * (x - u k) =
        (k.factorial : ℝ) * x - (b k : ℝ) := by
      dsimp [u]
      field_simp [hf.ne'] <;> ring
    have hu : ((k : ℝ) + 2) *
        |(k.factorial : ℝ) * x - (b k : ℝ)| ≤ 1 := by
      simpa only [mul_comm] using
        (le_div_iff₀ (by positivity : 0 < (k : ℝ) + 2)).mp (h k hk)
    rw [← he, abs_mul, abs_of_nonneg hf.le] at hu
    have hsmall : |x - u k| ≤ (k.factorial : ℝ) * |x - u k| := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hf1 (abs_nonneg (x - u k))
    rw [← hconst' k hk]
    exact (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans hu
  have hlim : x = u K := by
    by_contra hn
    have hd : 0 < |x - u K| := abs_pos.mpr (sub_ne_zero.mpr hn)
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / |x - u K|)
    let k : ℕ := max K M
    have hKk : K ≤ k := le_max_left _ _
    have hMk : M ≤ k := le_max_right _ _
    have hcast : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hMk
    have hlarge : (1 : ℝ) < (M : ℝ) * |x - u K| :=
      (div_lt_iff₀ hd).mp hM
    have hsmall := hbounded k hKk
    have hmono : (M : ℝ) * |x - u K| ≤ ((k : ℝ) + 2) * |x - u K| :=
      mul_le_mul_of_nonneg_right (by linarith) hd.le
    linarith
  exact hlim

theorem factorialRational_of_tailSmall (x : ℝ) (K : ℕ) (h : TailSmall x K) :
    ∃ b : ℤ, x = (b : ℝ) / (K.factorial : ℝ) := by
  classical
  have hAll : ∀ k : ℕ, ∃ b : ℤ, K ≤ k →
      |(k.factorial : ℝ) * x - (b : ℝ)| ≤ 1 / ((k : ℝ) + 2) := by
    intro k
    by_cases hk : K ≤ k
    · obtain ⟨b, hb⟩ := h k hk
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun hK => (hk hK).elim⟩
  choose b hb using hAll
  exact ⟨b K, factorialRational_of_tailWitnesses x K b hb⟩

/-- The first factorial denominator of a small tail already clears x. -/
theorem tailSmall_iff_factorial_integer (x : ℝ) (K : ℕ) :
    TailSmall x K ↔ ∃ z : ℤ, (K.factorial : ℝ) * x = (z : ℝ) := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := factorialRational_of_tailSmall x K h
    refine ⟨b, ?_⟩
    have hf : 0 < (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos K
    rw [hb]
    field_simp [hf.ne'] <;> ring
  · rintro ⟨b, hb⟩ k hk
    obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial hk
    have hdR : (k.factorial : ℝ) = (K.factorial : ℝ) * (d : ℝ) := by
      exact_mod_cast hd
    have he : (k.factorial : ℝ) * x = (((d : ℤ) * b : ℤ) : ℝ) := by
      rw [hdR]
      push_cast
      calc
        _ = (d : ℝ) * ((K.factorial : ℝ) * x) := by ring
        _ = _ := by rw [hb]
    refine ⟨(d : ℤ) * b, ?_⟩
    rw [he, sub_self, abs_zero]
    positivity

/-- Rational denominator clearing, independent of any zeta construction. -/
theorem rational_factorial_integer (q : ℚ) (k : ℕ) (hk : q.den ≤ k) :
    ∃ z : ℤ, (k.factorial : ℝ) * (q : ℝ) = (z : ℝ) := by
  obtain ⟨d, hd⟩ := Nat.dvd_factorial q.den_pos hk
  have hdR : (k.factorial : ℝ) = (q.den : ℝ) * (d : ℝ) := by
    exact_mod_cast hd
  have hp : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  refine ⟨q.num * (d : ℤ), ?_⟩
  rw [Rat.cast_def, hdR]
  push_cast
  field_simp [hp.ne'] <;> ring

/-- Exact universal characterization; applying it to zeta still requires
an independent proof of cofinal arithmetic separation. -/
theorem irrational_iff_cofinalFactorialSeparation (x : ℝ) :
    Irrational x ↔ CofinalFactorialSeparation x := by
  classical
  constructor
  · intro hx N
    by_contra hn
    have ht : TailSmall x N := by
      unfold TailSmall
      push_neg at hn
      exact hn
    obtain ⟨b, hb⟩ := factorialRational_of_tailSmall x N ht
    exact hx.ne_rational b (N.factorial : ℤ) (by simpa using hb)
  · intro h
    by_contra hn
    obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hn
    obtain ⟨k, hk, hs⟩ := h q.den
    obtain ⟨z, hz⟩ := rational_factorial_integer q k hk
    have hsep := hs z
    rw [hq, hz, sub_self, abs_zero] at hsep
    have hp : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith

end AttackOnZeta.FactorialSeparation
