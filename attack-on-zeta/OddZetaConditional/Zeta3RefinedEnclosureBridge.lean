import OddZetaConditional.Zeta3ShiftedBetaOptimizerEdge
import OddZetaConditional.Zeta3ShiftedComparisonEdge
import OddZetaConditional.Zeta3BetaAdmission

/-!
# A sharper all-order enclosure for the actual determinant roots

The shifted optimizer and finite comparison edges passed both assigned
native workers at source 46c70e63b5b64216d3df87755665e918dc6c3031.
This bridge first passes the finite comparison to the actual cube series,
then keeps one strictly positive remainder. The constructed shifted beta
optimizer is inserted after prefixing its coefficients with zero.

For every n >= 1, the unchanged error E_n satisfies

  1/((n+1)^2*(n+2)^2) < E_n < 1/(n*(n+1)^2*(n+2)).

No denominator-growth or arithmetic-cofinality premise is used. This is
an analytic enclosure, without an irrationality conclusion.

PREPARED_SOURCE: static preparation only; native acceptance of this
new bridge is unobserved.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3RefinedEnclosureBridge

open Filter
open scoped BigOperators Matrix Topology
open Zeta3CauchyComparison Zeta3MomentSeries Zeta3MomentQuadratic
open Zeta3ShiftedComparisonEdge (productKernel shiftedBetaMatrix)

private theorem quadratic_add {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    quadratic (A + B) u = quadratic A u + quadratic B u := by
  simp only [quadratic, Matrix.add_mulVec, dotProduct_add]

private theorem quadratic_sum_range {m : ℕ} (N : ℕ)
    (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    quadratic (∑ r ∈ Finset.range N, A r) u =
      ∑ r ∈ Finset.range N, quadratic (A r) u := by
  induction N with
  | zero => simp [quadratic]
  | succ N ih =>
      simp only [Finset.sum_range_succ, quadratic_add, ih]

/-- Positivity of the finite boundary term suffices for the limiting
upper bound; no separate boundary-term limit is required. -/
theorem upper_product_bound (m s : ℕ) (hs : 0 < s) (u : Fin m → ℝ) :
    quadratic (actualMoment m s) u ≤
      (1 / 2 : ℝ) * quadratic (productKernel m (s : ℝ)) u := by
  apply le_of_tendsto' (cubeEnergy_partialSums_tendsto m s u)
  intro N
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hfinite := quadratic_nonneg
    (Zeta3ShiftedComparisonEdge.finite_upper_comparison m N (s : ℝ) hsR) u
  rw [quadratic_sub, quadratic_smul, quadratic_sub, quadratic_sum_range] at hfinite
  have hboundary := quadratic_nonneg
    (Zeta3ShiftedComparisonEdge.productKernel_posDef m ((s : ℝ) + (N : ℝ))
      (by positivity)).posSemidef u
  linarith only [hfinite, hboundary]

private theorem harmonicReal_succ (s : ℕ) :
    (harmonic 3 (s + 1) : ℝ) =
      (harmonic 3 s : ℝ) + 1 / (((s + 1 : ℕ) : ℝ) ^ 3) := by
  have h := congrArg (fun q : ℚ => (q : ℝ))
    (Zeta3ReciprocalCubes.harmonic_succ 3 s)
  simpa using h

/-- Split off exactly the first reciprocal-cube matrix of the actual tail. -/
theorem actualMoment_split (m s : ℕ) :
    actualMoment m s =
      cubeKernel m ((s : ℝ) + 1) + actualMoment m (s + 1) := by
  ext i j
  simp only [actualMoment, Matrix.of_apply, Matrix.add_apply, cubeKernel_apply]
  have hindex : i.val + j.val + (s + 1) = (i.val + j.val + s) + 1 := by omega
  rw [hindex, harmonicReal_succ]
  simp only [Nat.cast_add, Nat.cast_one, add_assoc]
  ring

/-- The first comparison remainder is positive on every nonzero vector,
while the remaining tail is bounded non-strictly. -/
theorem shiftTwo_lt_shiftedBeta (m : ℕ) (u : Fin m → ℝ) (hu : u ≠ 0) :
    quadratic (actualMoment m 2) u < quadratic (shiftedBetaMatrix m) u := by
  have hgap := quadratic_pos
    (Zeta3ShiftedComparisonEdge.upper_remainder_posDef m 2 (by norm_num)) u hu
  rw [quadratic_sub, quadratic_smul, quadratic_sub] at hgap
  norm_num only at hgap
  have htail := upper_product_bound m 3 (by decide) u
  norm_num only [Nat.cast_ofNat] at htail
  have hsplit := congrArg
    (fun A : Matrix (Fin m) (Fin m) ℝ => quadratic A u) (actualMoment_split m 2)
  rw [quadratic_add] at hsplit
  norm_num only at hsplit
  change quadratic (actualMoment m 2) u <
    quadratic ((1 / 2 : ℝ) • productKernel m 2) u
  rw [quadratic_smul]
  linarith only [hgap, htail, hsplit]

/-- The finite row equations of the constructed shifted optimizer give
its exact quadratic energy in the comparison matrix. -/
theorem shifted_optimizer_energy (m : ℕ) :
    ∃ d : Fin (m + 1) → ℝ, (∑ i, d i) = 1 ∧
      quadratic (shiftedBetaMatrix (m + 1)) d =
        1 / (((m : ℝ) + 1) * ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 3)) := by
  obtain ⟨d, hd, hrows⟩ :=
    Zeta3ShiftedBetaOptimizerEdge.shifted_beta_optimizer_exists m
  refine ⟨d, hd, ?_⟩
  have hmul : (shiftedBetaMatrix (m + 1)) *ᵥ d =
      (fun _ => 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 3))) := by
    funext j
    change (∑ i, shiftedBetaMatrix (m + 1) j i * d i) = _
    simp only [Zeta3ShiftedComparisonEdge.shiftedBetaMatrix_apply]
    exact hrows j
  change d ⬝ᵥ ((shiftedBetaMatrix (m + 1)) *ᵥ d) = _
  rw [hmul]
  change (∑ i, d i *
      (1 / (((m : ℝ) + 1) * ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 3)))) = _
  rw [← Finset.sum_mul, hd, one_mul]

private theorem upper_error_of_shifted_test (n : ℕ) (U : ℝ) (d : Fin n → ℝ)
    (hd : (∑ i, d i) = 1) (hU : quadratic (shiftedBetaMatrix n) d ≤ U) :
    oddZeta 1 - root n < U := by
  let v : Fin (n + 1) → ℝ :=
    Fin.cons (α := fun _ : Fin (n + 1) => ℝ) 0 d
  have hv : (∑ i, v i) = 1 := by
    simpa [v, Fin.sum_univ_succ] using hd
  have hd0 : d ≠ 0 := by
    intro hz
    simp [hz] at hd
  have he : energy (oddZeta 1) v = quadratic (actualMoment n 2) d := by
    rw [← quadratic_actualMoment_zero]
    exact quadratic_cons_zero n d
  calc
    oddZeta 1 - root n ≤ energy (oddZeta 1) v :=
      energy_normalized_minimum (oddZeta 1) v hv
    _ = quadratic (actualMoment n 2) d := he
    _ < quadratic (shiftedBetaMatrix n) d := shiftTwo_lt_shiftedBeta n d hd0
    _ ≤ U := hU

private theorem refined_upper_succ (m : ℕ) :
    oddZeta 1 - (determinantRoot 3 (m + 1) : ℝ) <
      1 / ((((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 *
        (((m + 1 : ℕ) : ℝ) + 2)) := by
  obtain ⟨d, hd, he⟩ := shifted_optimizer_energy m
  have h := upper_error_of_shifted_test (m + 1)
    (1 / (((m : ℝ) + 1) * ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 3))) d hd he.le
  have hden : (((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 *
      (((m + 1 : ℕ) : ℝ) + 2) =
        ((m : ℝ) + 1) * ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 3) := by
    push_cast
    ring
  rw [hden]
  exact h

/-- The actual determinant error has the unchanged strict lower endpoint
and the sharper strict shifted-beta upper endpoint. -/
theorem zeta3_error_bounds (n : ℕ) (hn : 1 ≤ n) :
    1 / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2) <
        oddZeta 1 - (determinantRoot 3 n : ℝ) ∧
      oddZeta 1 - (determinantRoot 3 n : ℝ) <
        1 / ((n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) := by
  refine ⟨(Zeta3BetaAdmission.zeta3_error_bounds n hn).1, ?_⟩
  cases n with
  | zero => omega
  | succ m =>
      simpa only [Nat.succ_eq_add_one] using refined_upper_succ m

/-- The new interval has exact width 2/[n*(n+1)^2*(n+2)^2]. -/
theorem refined_interval_width (n : ℕ) (hn : 1 ≤ n) :
    1 / ((n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) -
        1 / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2) =
      2 / ((n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : 0 < (n : ℝ) + 1 := by positivity
  have h2 : 0 < (n : ℝ) + 2 := by positivity
  field_simp [hnR.ne', h1.ne', h2.ne'] <;> ring

/-- The midpoint gives a rational one-root correction with half the
refined interval width as an absolute error bound. No sign or nonzero
claim is made for this corrected error. -/
theorem midpoint_error_bound (n : ℕ) (hn : 1 ≤ n) :
    |oddZeta 1 - (determinantRoot 3 n : ℝ) -
        1 / ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2)| <
      1 / ((n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : 0 < (n : ℝ) + 1 := by positivity
  have h2 : 0 < (n : ℝ) + 2 := by positivity
  have hmid :
      1 / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2) +
        1 / ((n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) =
      2 * (1 / ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2)) := by
    field_simp [hnR.ne', h1.ne', h2.ne'] <;> ring
  have h := zeta3_error_bounds n hn
  have hw := refined_interval_width n hn
  have htwo :
      (2 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2) =
        2 * (1 / ((n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2)) := by
    ring
  rw [htwo] at hw
  apply abs_lt.mpr
  constructor <;> linarith only [h.1, h.2, hmid, hw]

end AttackOnZeta.Zeta3RefinedEnclosureBridge
