import AperyZeta5.Kernel_uncompiled

/-! AZ02-AZ03. Concrete rational coefficients, not abstract zeta witnesses.
The partial-fraction and series identities remain explicit providers. -/

open Finset
open scoped BigOperators

namespace AperyZeta5

def harmonic (s m : ℕ) : ℚ :=
  ∑ j ∈ range m, (1 : ℚ) / ((j : ℚ) + 1) ^ s

def poleA (n j : ℕ) : ℕ :=
  (Nat.choose (2 * n) j) ^ 2 * (Nat.choose (n + j) n) ^ 4

def poleB (n j : ℕ) : ℚ :=
  (poleA n j : ℚ) *
    (6 * harmonic 1 j - 4 * harmonic 1 (n + j) -
      2 * harmonic 1 (2 * n - j))

def coeffA (n : ℕ) : ℕ :=
  ∑ j ∈ range (2 * n + 1), poleA n j

def coeffB (n : ℕ) : ℚ :=
  ∑ j ∈ range (2 * n + 1),
    ((poleA n j : ℚ) * harmonic 5 j + poleB n j * harmonic 4 j / 4)

def rationalApprox (n : ℕ) : ℚ :=
  coeffB n / (coeffA n : ℚ)

theorem coeffA_pos (n : ℕ) : 0 < coeffA n := by
  have hh : poleA n 0 ≤ coeffA n := by
    unfold coeffA
    exact Finset.single_le_sum (f := fun j => poleA n j)
      (fun j _ => Nat.zero_le _) (by simp)
  have heq : poleA n 0 = 1 := by simp [poleA]
  rw [heq] at hh
  omega

noncomputable section

def zeta5 : ℝ := (riemannZeta (5 : ℂ)).re

def raw (n : ℕ) : ℝ :=
  (coeffA n : ℝ) * zeta5 - (coeffB n : ℝ)

def PartialFractions : Prop :=
  ∀ n : ℕ, ∀ z : ℂ, baseDen n z * tailDen n z ≠ 0 →
    extendedKernel n z =
      ∑ j ∈ range (2 * n + 1),
        ((poleA n j : ℂ) / (z + (j : ℂ)) ^ 2 +
          (poleB n j : ℂ) / (z + (j : ℂ)))

def PoleCancellation : Prop :=
  ∀ n : ℕ, (∑ j ∈ range (2 * n + 1), poleB n j) = 0

def SeriesSummable : Prop :=
  ∀ n : ℕ, Summable (fun l : ℕ => thirdDerivative n ((l : ℂ) + 1))

/-- AZ03 receiver contract: the actual Riemann zeta value, not a surrogate. -/
def SeriesIdentification : Prop :=
  ∀ n : ℕ, raw n = seriesValue n

theorem raw_zero_readout (n : ℕ) (hz : raw n = 0) :
    zeta5 = (rationalApprox n : ℝ) := by
  have ha : (coeffA n : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (coeffA_pos n))
  have heq : (coeffA n : ℝ) * zeta5 = (coeffB n : ℝ) :=
    sub_eq_zero.mp hz
  rw [rationalApprox, Rat.cast_div, Rat.cast_natCast]
  exact (eq_div_iff ha).2 (by simpa only [mul_comm] using heq)

end

end AperyZeta5
