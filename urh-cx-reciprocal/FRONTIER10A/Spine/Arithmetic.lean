import Mathlib

/-! C01–C03. Local Euler coefficients, integrated prime products,
and exact integer compression across a gap in a signed prefix. -/
set_option autoImplicit false

namespace URHConditional.FRONTIER10A

namespace C01

variable {R : Type*} [CommRing R]

/-- The signed local polynomial is 1 - ∑ cⱼ tʲ. -/
def coeff (d : ℕ) (c : ℕ → R) (j : ℕ) : R := if j ≤ d then c j else 0

def denominator (d : ℕ) (c : ℕ → R) : ℕ → R
  | 0 => 1
  | j + 1 => -coeff d c (j + 1)

/-- The coefficient of t⁰ is set to zero. At t^(k+1), index j means j+1. -/
def tau (d : ℕ) (c : ℕ → R) : ℕ → R
  | 0 => 0
  | k + 1 => ((k + 1 : ℕ) : R) * coeff d c (k + 1) +
      ∑ j ∈ Finset.range (min d k), c (j + 1) * tau d c (k - j)
termination_by n => n
decreasing_by omega

theorem step (d : ℕ) (c : ℕ → R) (k : ℕ) :
    tau d c (k + 1) = ((k + 1 : ℕ) : R) * coeff d c (k + 1) +
      ∑ j ∈ Finset.range (min d k), c (j + 1) * tau d c (k - j) := by
  rw [tau]

/-- Coefficientwise D(t) U(t) = -t D'(t). -/
def EulerLaw (d : ℕ) (c u : ℕ → R) : Prop :=
  ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), denominator d c j * u (n - j)) =
    -(n : R) * denominator d c n

private theorem truncate_sum (d k : ℕ) (c u : ℕ → R) :
    (∑ j ∈ Finset.range k, coeff d c (j + 1) * u (k - j)) =
      ∑ j ∈ Finset.range (min d k), c (j + 1) * u (k - j) := by
  have sub : Finset.range (min d k) ⊆ Finset.range k :=
    Finset.range_mono (min_le_right _ _)
  have tail : ∀ j ∈ Finset.range k, j ∉ Finset.range (min d k) →
      coeff d c (j + 1) * u (k - j) = 0 := by
    intro j hj hn
    rw [Finset.mem_range] at hj hn
    rw [coeff, if_neg (show ¬ (j + 1 ≤ d) by omega), zero_mul]
  rw [← Finset.sum_subset sub tail]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [Finset.mem_range] at hj
  rw [coeff, if_pos (show j + 1 ≤ d by omega)]

private theorem recurrence (d : ℕ) (c u : ℕ → R) (hu : u 0 = 0) (k : ℕ) :
    ((∑ j ∈ Finset.range (k + 1 + 1), denominator d c j * u (k + 1 - j)) =
      -((k + 1 : ℕ) : R) * denominator d c (k + 1)) ↔
    u (k + 1) = ((k + 1 : ℕ) : R) * coeff d c (k + 1) +
      ∑ j ∈ Finset.range (min d k), c (j + 1) * u (k - j) := by
  have shifted :
      (∑ j ∈ Finset.range (k+1), denominator d c (j+1) * u (k+1-(j+1))) =
        -(∑ j ∈ Finset.range (min d k), c (j+1) * u (k-j)) := by
    rw [← truncate_sum d k c u, Finset.sum_range_succ, Nat.sub_self, hu,
      mul_zero, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [show k+1-(j+1) = k-j by omega, denominator, neg_mul]
  rw [Finset.sum_range_succ', shifted]
  simp only [denominator, Nat.sub_zero, one_mul, neg_mul, mul_neg, neg_neg]
  constructor <;> intro e <;> linear_combination e

/-- The computed series is the unique solution of the local Euler law. -/
theorem main (d : ℕ) (c u : ℕ → R) : EulerLaw d c u ↔ u = tau d c := by
  constructor
  · intro h
    have hu : u 0 = 0 := by simpa [denominator] using h 0
    have upto (n : ℕ) : ∀ i ≤ n, u i = tau d c i := by
      induction n with
      | zero =>
        intro i hi
        rw [show i = 0 by omega, hu, tau]
      | succ k ih =>
        intro i hi
        by_cases le : i ≤ k
        · exact ih i le
        rw [show i = k+1 by omega, (recurrence d c u hu k).mp (h (k+1)), step]
        apply congrArg (fun z : R => ((k + 1 : ℕ) : R) * coeff d c (k + 1) + z)
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [ih (k - j) (Nat.sub_le _ _)]
    exact funext fun n => upto n n le_rfl
  · rintro rfl
    intro n
    cases n with
    | zero => simp [denominator, tau]
    | succ k => exact (recurrence d c (tau d c) (by rw [tau]) k).mpr (step d c k)

noncomputable def primePower (p d : ℕ) (c : ℕ → ℂ) (k : ℕ) : ℝ :=
  Real.log (p : ℝ) * (tau d c k).re

theorem primePower_eq (p d : ℕ) (c u : ℕ → ℂ) (h : EulerLaw d c u) (k : ℕ) :
    primePower p d c k = Real.log (p : ℝ) * (u k).re := by
  unfold primePower
  rw [(main d c u).mp h]

end C01

namespace C02

/-- Apply with f the evaluation function of the selected integral polynomial. -/
def rootCount (f : ℤ → ℤ) (p : ℕ) : ℕ :=
  ((Finset.range p).filter fun (u : ℕ) => f (u : ℤ) % (p : ℤ) = 0).card

def primesBelow (N : ℕ) : Finset ℕ := (Finset.range N).filter Nat.Prime

def integrated (A : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∏ p ∈ primesBelow N, p ^ ((N - p) * A p)

def level (A : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∏ p ∈ primesBelow (N + 1), p ^ A p

private theorem prime_of_mem {N p : ℕ} (hp : p ∈ primesBelow N) : p.Prime :=
  (Finset.mem_filter.mp hp).2

theorem positive (A : ℕ → ℕ) (N : ℕ) : 0 < integrated A N := by
  unfold integrated
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (prime_of_mem hp).pos _

theorem step (A : ℕ → ℕ) (N : ℕ) :
    integrated A (N + 1) = integrated A N * level A N := by
  have old : (∏ p ∈ primesBelow (N + 1), p ^ ((N - p) * A p)) = integrated A N := by
    unfold integrated primesBelow
    simp only [Finset.prod_filter]
    rw [Finset.prod_range_succ]
    simp
  rw [← old]
  unfold integrated level
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hpN := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  rw [show N + 1 - p = N - p + 1 by omega, add_mul, one_mul, pow_add]

theorem log_integrated (A : ℕ → ℕ) (N : ℕ) :
    Real.log (integrated A N : ℝ) =
      ∑ j ∈ Finset.range N, ∑ p ∈ primesBelow (j+1), (A p : ℝ) * Real.log (p : ℝ) := by
  induction N with
  | zero => simp [integrated, primesBelow]
  | succ N ih =>
    have hp : (integrated A N : ℝ) ≠ 0 := by exact_mod_cast (positive A N).ne'
    have hq : (level A N : ℝ) ≠ 0 := by
      have hh : 0 < level A N := by
        unfold level
        apply Finset.prod_pos
        intro p h
        exact pow_pos (prime_of_mem h).pos _
      exact_mod_cast hh.ne'
    have hn : ∀ p ∈ primesBelow (N+1), ((p ^ A p : ℕ) : ℝ) ≠ 0 := by
      intro p h
      have hh : 0 < p ^ A p := pow_pos (prime_of_mem h).pos _
      exact_mod_cast hh.ne'
    rw [step, Nat.cast_mul, Real.log_mul hp hq, ih, Finset.sum_range_succ]
    unfold level
    rw [Nat.cast_prod, Real.log_prod hn]
    simp only [Nat.cast_pow, Real.log_pow]

/-- The j=0 summand is empty. The quotient is exact in ℕ. -/
theorem main (f : ℤ → ℤ) (N : ℕ) :
    integrated (rootCount f) (N+1) / integrated (rootCount f) N = level (rootCount f) N ∧
    Real.log (integrated (rootCount f) N : ℝ) =
      ∑ j ∈ Finset.range N, ∑ p ∈ primesBelow (j+1),
        (rootCount f p : ℝ) * Real.log (p : ℝ) := by
  refine ⟨?_, log_integrated (rootCount f) N⟩
  rw [step, Nat.mul_div_cancel_left _ (positive (rootCount f) N)]

end C02

namespace C03

def running (w : ℕ → ℤ) (c : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => running w c k + w (k+1) - c

def clip (a c : ℤ) (l : ℕ) : ℕ := min l (a / c).toNat

/-- Integer division is exact here because l*(l+1) is even. -/
def gapArea (a c : ℤ) (l : ℕ) : ℤ :=
  if c = 0 then (l : ℤ) * |a| else
    let r : ℤ := clip a c l
    (2*r - l) * a + c * ((l : ℤ) * (l + 1) / 2 - r * (r + 1))

private theorem twice_area (a c : ℤ) (hc : 0 < c) (l : ℕ) :
    2 * (∑ j ∈ Finset.range l, |a - c * ((j : ℤ) + 1)|) =
      let r : ℤ := clip a c l
      2 * (2*r - l) * a + c * ((l : ℤ) * (l+1) - 2*r*(r+1)) := by
  dsimp only [clip]
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    by_cases h : l + 1 ≤ (a / c).toNat
    · have hq : (l : ℤ) + 1 ≤ a / c := by omega
      have hs : 0 ≤ a - c * ((l : ℤ) + 1) := by
        have hmul := mul_le_mul_of_nonneg_left hq hc.le
        linarith only [hmul, Int.emod_add_mul_ediv a c, Int.emod_nonneg a hc.ne']
      rw [abs_of_nonneg hs, min_eq_left (show l ≤ (a / c).toNat by omega), min_eq_left h]
      push_cast
      ring
    · have hq : a / c + 1 ≤ (l : ℤ) + 1 := by omega
      have hs : a - c * ((l : ℤ) + 1) ≤ 0 := by
        have hmul := mul_le_mul_of_nonneg_left hq hc.le
        linarith only [hmul, Int.emod_add_mul_ediv a c, Int.emod_lt_of_pos a hc]
      rw [abs_of_nonpos hs, min_eq_right (show (a / c).toNat ≤ l by omega),
        min_eq_right (show (a / c).toNat ≤ l+1 by omega)]
      push_cast
      ring

theorem sum_gap (a c : ℤ) (hc : 0 ≤ c) (l : ℕ) :
    (∑ j ∈ Finset.range l, |a - c * ((j : ℤ) + 1)|) = gapArea a c l := by
  rcases hc.eq_or_lt with h | hp
  · subst c
    simp [gapArea, nsmul_eq_mul]
  have even : 2 * ((l : ℤ) * (l+1) / 2) = (l : ℤ) * (l+1) := by
    have he : ∃ t : ℤ, (l : ℤ) * (l+1) = 2*t := by
      induction l with
      | zero => exact ⟨0, by norm_num⟩
      | succ n ih =>
        obtain ⟨t, ht⟩ := ih
        refine ⟨t + (n : ℤ) + 1, ?_⟩
        push_cast
        linarith only [ht]
    obtain ⟨t, ht⟩ := he
    omega
  have hh := twice_area a c hp l
  simp only [gapArea, if_neg hp.ne']
  have hmul : c * (2 * ((l : ℤ) * (l+1) / 2)) = c * ((l : ℤ) * (l+1)) :=
    congrArg (fun z : ℤ => c * z) even
  dsimp only at hh
  linarith only [hh, hmul]

/-- No condition on the prefix preceding i is required. -/
theorem main (w : ℕ → ℤ) (c : ℤ) (hc : 0 ≤ c) (i l : ℕ)
    (hz : ∀ j < l, w (i + j + 1) = 0) :
    (∑ j ∈ Finset.range l, |running w c (i + j + 1)|) = gapArea (running w c i) c l := by
  have affine (j : ℕ) (hj : j ≤ l) :
      running w c (i+j) = running w c i - c * (j : ℤ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hzero := hz j (show j < l from hj)
      rw [show i + j.succ = i + j + 1 by omega, running, hzero, ih (by omega),
        Nat.cast_succ]
      ring
  rw [← sum_gap (running w c i) c hc l]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [Nat.add_assoc, affine (j+1) (Finset.mem_range.mp hj), Nat.cast_add, Nat.cast_one]

end C03
end URHConditional.FRONTIER10A
