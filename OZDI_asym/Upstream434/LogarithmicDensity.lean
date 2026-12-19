/- Standalone source for openai/math at d8a83e95f2784780115951f4e26343f0de305676, Lean 4.34.1.
The shared deduction below matches OZDI_asym/LogarithmicDensity/Hoffman.lean.
The last theorem uses the actual upstream declaration. -/
import OAI.NumberTheory.Transcendence.MixedTate.HoffmanBasis
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.LiminfLimsup
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The numerical logarithmic bound from the Hoffman theorem

This module uses only Mathlib so that the same deduction can be elaborated
in the project's Lean environment and in the upstream OAI environment.
The latter supplies the theorem itself. No additional axiom is declared.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.HoffmanDensity

open Filter
open scoped Classical

/-- Exact type of the upstream declaration, with π at none. -/
def PiOddIndependent : Prop :=
  AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
    | (none : Option ℕ) => (Real.pi : ℂ)
    | some n => riemannZeta (2 * n + 3))

theorem site (h : PiOddIndependent) (j : ℕ) :
    Transcendental ℚ (riemannZeta ((2 * j + 3 : ℕ) : ℂ)) := by
  unfold PiOddIndependent at h
  have ht : Transcendental (algebraicClosure ℚ ℂ) (riemannZeta (2 * (j : ℂ) + 3)) :=
    h.transcendental (some j)
  have ht' := Transcendental.of_tower_top ℚ ht
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using ht'

/-- The project starts at j = 1, corresponding to ζ(5). -/
def mass (N : ℕ) : ℝ :=
  ∑ j ∈ (Finset.Icc 1 N).filter (fun j : ℕ =>
    Transcendental ℚ (riemannZeta ((2 * j + 3 : ℕ) : ℂ))), (1 : ℝ) / j

theorem mass_eq_harmonic (h : PiOddIndependent) (N : ℕ) :
    mass N = (harmonic N : ℝ) := by
  have he : (Finset.Icc 1 N).filter (fun j : ℕ =>
      Transcendental ℚ (riemannZeta ((2 * j + 3 : ℕ) : ℂ))) = Finset.Icc 1 N := by
    ext j
    rw [Finset.mem_filter, and_iff_left (site h j)]
  unfold mass
  rw [he]
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

/-- The frozen ρ/2 target at ρ = 1. -/
theorem half (h : PiOddIndependent) :
    (1 : ℝ) / 2 ≤ liminf (fun N : ℕ => mass N / Real.log N) atTop := by
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) := ht.eventually_ge_atTop 1
  have hu : ∀ᶠ n : ℕ in atTop, mass n / Real.log n ≤ 2 := by
    filter_upwards [he] with n hn
    rw [mass_eq_harmonic h, div_le_iff₀ (zero_lt_one.trans_le hn)]
    linarith only [hn, harmonic_le_one_add_log n]
  apply le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop hu)
  filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  rw [mass_eq_harmonic h, le_div_iff₀ (zero_lt_one.trans_le hn)]
  have hl : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hn0) (Nat.cast_le.mpr (Nat.le_succ n))
  linarith only [hn, hl, log_add_one_le_harmonic n]

end Secondgen.Admission.OZDIAsym.HoffmanDensity

end

/-! The upstream entry point has no arithmetic hypotheses. -/

namespace Secondgen.Admission

open Filter
open scoped Classical

theorem OZDI_LOGARITHMIC_DENSITY_unconditional :
    (1 : ℝ) / 2 ≤ liminf (fun N : ℕ =>
      (∑ j ∈ (Finset.Icc 1 N).filter (fun j : ℕ =>
        Transcendental ℚ (riemannZeta ((2 * j + 3 : ℕ) : ℂ))), (1 : ℝ) / j) /
        Real.log N) atTop := by
  exact OZDIAsym.HoffmanDensity.half
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta

#print axioms OZDI_LOGARITHMIC_DENSITY_unconditional

end Secondgen.Admission
