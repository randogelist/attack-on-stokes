import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_02.RelativeTailProvider
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_RELATIVE_DIRICHLET_ASYMPTOTIC.«main-endpoints».Endpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! Scoped KX03 relative dominance. Prepared proof source; native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.Frontdoor
open scoped BigOperators

/-- The exact local linear-separation contract follows from full-range
summability and KX02's two-sided scaled band. The factor a/2 is a
uniform surviving leading coefficient, not a new input. -/
theorem kx03_relative_linear_from_band
    (hSum : FullRangeSummability) (hBand : RelativeShiftBand) :
    RelativeLinearSeparation := by
  intro b hb g hg
  obtain ⟨N, hN, a, ha, J, hJ⟩ := hBand g hg
  refine ⟨N, hN, a/2, by positivity, J, ?_⟩
  intro j c d hj hdiff
  let q : ℝ := (denom b (j+1) : ℝ)
  let p : ℝ := (N : ℝ)^(2*(j+1))
  have hq : 0 < q := denom_cast_positive b (j+1)
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hp : 0 < p := pow_pos (by linarith : 0 < (N : ℝ)) _
  have hlead : a/p ≤ ‖relationShift g (j+1)‖ := by
    apply (div_le_iff₀ hp).2
    simpa only [p, mul_comm] using (hJ (j+1) (by omega)).1
  have hupper : ∀ n : ℕ, j+1 ≤ n →
      ‖relationShift g (n+1)‖ ≤ 3*a/p := by
    intro n hn
    have hpow : p ≤ (N : ℝ)^(2*(n+1)) := by
      dsimp [p]
      exact pow_le_pow_right₀ hNreal (by omega)
    apply (le_div_iff₀ hp).2
    calc
      ‖relationShift g (n+1)‖ * p ≤
          ‖relationShift g (n+1)‖ * (N : ℝ)^(2*(n+1)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ ≤ 3*a := by
        simpa only [mul_comm] using (hJ (n+1) (by omega)).2
  have hfirst : digitScale j c d * (a/p) ≤ ‖ax06SubspineTerm g c d j‖ := by
    rw [kx03_first_norm_eq]
    exact mul_le_mul_of_nonneg_left hlead (kx03_digitScale_nonneg c d j)
  have htail0 := kx03_tail_le_of_shift_upper hb g c d j (3*a/p)
    (by positivity) hupper
  have hds : 1/q ≤ digitScale j c d :=
    kx03_digitScale_ge_inv_denom c d j hdiff.2
  have htail : ‖ax06SubspineTail g c d j‖ ≤ digitScale j c d * (a/p)/2 := by
    calc
      _ ≤ (3*a/p) * (1/(6*q)) := htail0
      _ = (1/q) * (a/p)/2 := by
        field_simp [hp.ne', hq.ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hds (by positivity)) (by norm_num)
  have hsplit := kx03_signed_split (hSum b 1 hb (by norm_num) le_rfl)
    g c d j hdiff.1
  have hrev : ‖ax06SubspineTerm g c d j‖ ≤
      ‖linearDelta g c d‖ + ‖ax06SubspineTail g c d j‖ := by
    calc
      ‖ax06SubspineTerm g c d j‖ =
          ‖linearDelta g c d - ax06SubspineTail g c d j‖ := by
        rw [hsplit]
        simp
      _ ≤ _ := norm_sub_le _ _
  have hscale : dominanceScale (a/2) N j c d =
      digitScale j c d * (a/p)/2 := by
    change (a/2) * digitScale j c d / p = _
    ring
  rw [hscale]
  linarith only [hfirst, htail, hrev]

end NumberTheory.FrontdoorSpecialisation2.Kings
