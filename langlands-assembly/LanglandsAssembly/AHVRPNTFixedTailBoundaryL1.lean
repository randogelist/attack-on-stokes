import LanglandsAssembly.AHVRPNTFixedTailPrincipalCellBound
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailBoundaryL1

open AHVRPNTSharpCutoff

/-!
# L1 realization of the critical boundary sequence

For every positive cutoff X, the finite corrected critical-line boundary
response is continuous in the height variable. Hence on every compact height
interval [-T,T] it defines an element of L1.

The norm of this L1 vector is exactly the already-defined localL1 boundary
norm. This is the receiving interface needed by the quantitative Banach-Abel
lemma.

No asymptotic arithmetic estimate is used in constructing the L1 vectors.
-/

theorem criticalPoint_continuous :
    Continuous criticalPoint := by
  unfold criticalPoint
  fun_prop

theorem criticalPoint_re_pos (t : ℝ) :
    0 < (criticalPoint t).re := by
  simp [criticalPoint]

private theorem finitePrimeSum_critical_continuous
    {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    Continuous (fun t => primeSum χ X (criticalPoint t)) := by
  unfold primeSum
  apply continuous_finsetSum
  intro n hn
  by_cases h : n = 0
  · subst n
    simp only [LSeries.term_zero]
    exact continuous_const
  · simp only [LSeries.term_of_ne_zero h]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast h
    letI : NeZero (n : ℂ) := ⟨hn'⟩
    exact continuous_const.div₀
      ((Complex.continuous_const_cpow (n : ℂ)).comp criticalPoint_continuous)
      (fun t => Complex.cpow_ne_zero_iff.mpr (.inl hn'))

private theorem principalCriticalCorrection_continuous
    (X : ℕ) (hX : 1 ≤ X) :
    Continuous (fun t : ℝ =>
      ∫ u in (1 : ℝ)..(X : ℝ), (u : ℂ) ^ (-criticalPoint t)) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  apply intervalIntegral.continuous_of_dominated_interval
    (μ := volume) (bound := fun _ : ℝ => (1 : ℝ))
  · intro t
    have hm : Measurable (fun u : ℝ => (u : ℂ) ^ (-criticalPoint t)) :=
      Complex.continuous_ofReal.measurable.pow measurable_const
    exact hm.aestronglyMeasurable
  · intro t
    apply Filter.Eventually.of_forall
    intro u hu
    rw [uIoc_of_le hX1] at hu
    have hu1 : 1 ≤ u := hu.1.le
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hu1)]
    apply Real.rpow_le_one_of_one_le_of_nonpos hu1
    rw [Complex.neg_re]
    exact neg_nonpos.mpr (criticalPoint_re_pos t).le
  · exact intervalIntegrable_const
  · apply Filter.Eventually.of_forall
    intro u hu
    rw [uIoc_of_le hX1] at hu
    have hu0 : 0 < u := zero_lt_one.trans hu.1
    letI : NeZero (u : ℂ) := ⟨Complex.ofReal_ne_zero.mpr hu0.ne'⟩
    exact (Complex.continuous_const_cpow (u : ℂ)).comp
      criticalPoint_continuous.neg

private theorem correctedPrimeSum_critical_continuous
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X : ℕ) (hX : 1 ≤ X) :
    Continuous (fun t => correctedPrimeSum χ X (criticalPoint t)) := by
  unfold correctedPrimeSum
  by_cases hq : q = 1
  · simp only [if_pos hq]
    exact (finitePrimeSum_critical_continuous χ X).sub
      (principalCriticalCorrection_continuous X hX)
  · simp only [if_neg hq, sub_zero]
    exact finitePrimeSum_critical_continuous χ X

/-- Continuity of the actual critical boundary sum at every positive cutoff. -/
theorem BOUNDARY_SUM_CONTINUOUS
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X : ℕ) (hX : 1 ≤ X) :
    Continuous (boundarySum χ X) := by
  unfold boundarySum
  exact Complex.continuous_re.comp
    (correctedPrimeSum_critical_continuous χ X hX)

/-- Boundary sums are integrable on every compact height interval. -/
theorem boundarySum_integrableOn_Icc
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T : ℝ) (X : ℕ) (hX : 1 ≤ X) :
    IntegrableOn (boundarySum χ X) (Icc (-T) T) :=
  (BOUNDARY_SUM_CONTINUOUS χ X hX).integrableOn_Icc

/-- Successor-indexed integrability proof for the compact-height boundary vector. -/
def boundaryIntegrable
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T : ℝ) (n : ℕ) :
    Integrable (boundarySum χ (n + 1))
      (volume.restrict (Icc (-T) T)) :=
  boundarySum_integrableOn_Icc χ T (n + 1) (by omega)

/-- Use successor indexing so positivity of the cutoff is built into the
sequence type. -/
def boundaryL1
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T : ℝ) (n : ℕ) :
    ℝ →₁[volume.restrict (Icc (-T) T)] ℝ :=
  (boundaryIntegrable χ T n).toL1 (boundarySum χ (n + 1))

/-- The L1 norm is exactly the project's existing localL1 boundary norm. -/
theorem norm_boundaryL1
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T : ℝ) (n : ℕ) :
    ‖boundaryL1 χ T n‖ =
      localL1 (boundarySum χ (n + 1)) T := by
  unfold boundaryL1 localL1
  rw [L1.norm_eq_integral_norm]
  calc
    (∫ t,
        ‖(boundaryIntegrable χ T n).toL1
            (boundarySum χ (n + 1)) t‖
        ∂volume.restrict (Icc (-T) T))
        =
      ∫ t, ‖boundarySum χ (n + 1) t‖
        ∂volume.restrict (Icc (-T) T) := by
          apply integral_congr_ae
          exact ((boundaryIntegrable χ T n).coeFn_toL1).fun_comp norm
    _ = ∫ t in Icc (-T) T,
        |boundarySum χ (n + 1) t| := by
          simp only [Real.norm_eq_abs]

/-- A scaled-boundary hypothesis converts directly to an L1 norm bound. -/
theorem boundaryL1_norm_le_of_scaled
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T ε C : ℝ)
    (hscaled :
      ∀ X : ℕ, scaledBoundaryNorm χ T ε X ≤ C)
    (n : ℕ) :
    ‖boundaryL1 χ T n‖ ≤
      C * Real.rpow ((n + 2 : ℕ) : ℝ) ε := by
  rw [norm_boundaryL1]
  have h := hscaled (n + 1)
  unfold scaledBoundaryNorm at h
  have hp :
      0 < Real.rpow (((n + 1) + 1 : ℕ) : ℝ) ε :=
    Real.rpow_pos_of_pos (by positivity) _
  have hmul := (div_le_iff₀ hp).mp h
  simpa [Nat.add_assoc] using hmul

end AHVRPNTFixedTailBoundaryL1
end LanglandsAssembly
