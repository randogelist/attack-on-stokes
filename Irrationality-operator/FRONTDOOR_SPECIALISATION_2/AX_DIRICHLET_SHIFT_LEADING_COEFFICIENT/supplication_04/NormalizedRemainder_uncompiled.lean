import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.supplication_03.DirichletShiftExpansion_uncompiled
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! B03.5–B03.6; N09–N12. Exact scaled residual via HasSum subtraction of one atom.
Initial construction, not natively compiled. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

/-- The uniform all-shift estimate, with the frozen constant relationBound.
The leading atom is removed before bounding the tail. -/
theorem ax03_normalizedRemainder (g : DirichletLIndex →₀ ℂ) (N : ℕ)
    (hN : 1 ≤ N)
    (hbelow : ∀ n : ℕ, n < N → relationCoefficient g n = 0)
    (r : ℕ) :
    ‖(N : ℂ) ^ (2 * r) * relationShift g r - relationCoefficient g N‖ ≤
      relationBound g * ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ (2 * r) := by
  classical
  let ρ : ℝ := (N : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hρ0 : 0 ≤ ρ := by
    dsimp [ρ]
    positivity
  have hN0 : (N : ℂ) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by omega)
  have hscaled := (ax03_relation_hasSum g r).mul_left ((N : ℂ) ^ (2 * r))
  have hsingle : HasSum
      (fun n : ℕ => if n = N then relationCoefficient g N else 0)
      (relationCoefficient g N) :=
    hasSum_ite_eq N (relationCoefficient g N)
  have hmajor := (ax03_majorant_hasSum g).mul_right (ρ ^ (2 * r))
  refine (hscaled.sub hsingle).norm_le_of_bounded hmajor ?_
  intro n
  have hnonneg : 0 ≤ ax03RelationMass g * ax03Cubic n * ρ ^ (2 * r) :=
    mul_nonneg (mul_nonneg (ax03_relationMass_nonneg g) (ax03_cubic_nonneg n))
      (pow_nonneg hρ0 _)
  change ‖(N : ℂ) ^ (2 * r) * (relationCoefficient g n / (n : ℂ) ^ (2 * r)) -
      (if n = N then relationCoefficient g N else 0)‖ ≤
    ax03RelationMass g * ax03Cubic n * ρ ^ (2 * r)
  by_cases heq : n = N
  · subst n
    have hp : (N : ℂ) ^ (2 * r) ≠ 0 := pow_ne_zero _ hN0
    have hc : (N : ℂ) ^ (2 * r) *
        (relationCoefficient g N / (N : ℂ) ^ (2 * r)) = relationCoefficient g N := by
      field_simp [hp]
    rw [if_pos rfl, hc, sub_self, norm_zero]
    exact hnonneg
  by_cases hlt : n < N
  · rw [if_neg heq, hbelow n hlt, zero_div, mul_zero, sub_zero, norm_zero]
    exact hnonneg
  have hNn : N + 1 ≤ n := by omega
  have hcast : ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hratio : (N : ℝ) / (n : ℝ) ≤ ρ := by
    dsimp [ρ]
    apply (div_le_div_iff₀ hn0 (by positivity)).2
    exact mul_le_mul_of_nonneg_left hcast (by positivity)
  have hratio0 : 0 ≤ (N : ℝ) / (n : ℝ) := by positivity
  rw [if_neg heq, sub_zero]
  calc
    _ = ‖relationCoefficient g n‖ * ((N : ℝ) / (n : ℝ)) ^ (2 * r) := by
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, div_pow,
        div_eq_mul_inv]
      ring
    _ ≤ _ :=
      mul_le_mul (ax03_relationCoefficient_norm_le g n)
        (pow_le_pow_left₀ hratio0 hratio (2 * r))
        (pow_nonneg hratio0 _)
        (mul_nonneg (ax03_relationMass_nonneg g) (ax03_cubic_nonneg n))

end NumberTheory.FrontdoorSpecialisation2
