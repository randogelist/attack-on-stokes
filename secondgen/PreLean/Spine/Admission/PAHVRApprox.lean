import PreLean.Spine.Admission.PFunctional
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Ring

/-!
# Accuracy of fixed polynomial evaluations

For each fixed polynomial, the coordinate errors scaled by 2^n tending to zero
suffice for the same limit after evaluation. The product step uses ordinary
convergence of a single coordinate alongside the two scaled errors.
-/

namespace Secondgen.Admission

open Filter
open scoped Topology

theorem ahvr_approx_eval {X : ℕ → Index → ℂ}
    (hX : ∀ i, Tendsto (fun n : ℕ => (2 : ℝ) ^ n * ‖X n i - zetaJet i‖) atTop (𝓝 0))
    (p : Poly) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ n * ‖MvPolynomial.aeval (X n) p - evalP p‖)
      atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ =>
      (2 : ℂ) ^ n * (MvPolynomial.aeval (X n) p - evalP p)) atTop (𝓝 0) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp only [evalP, MvPolynomial.aeval_C, sub_self, mul_zero]
      exact tendsto_const_nhds
    | add p q hp hq =>
      have h := hp.add hq
      rw [add_zero] at h
      refine h.congr' (Eventually.of_forall fun n => ?_)
      simp only [map_add]
      ring
    | mul_X p i hp =>
      have hx : Tendsto (fun n : ℕ => X n i) atTop (𝓝 (zetaJet i)) := by
        apply tendsto_iff_norm_sub_tendsto_zero.mpr
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (hX i)
        exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_two)
      have hi : Tendsto (fun n : ℕ => (2 : ℂ) ^ n * (X n i - zetaJet i)) atTop (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        simpa only [norm_mul, norm_pow, Complex.norm_two] using hX i
      have h := (hp.mul hx).add (hi.const_mul (evalP p))
      rw [zero_mul, mul_zero, add_zero] at h
      refine h.congr' (Eventually.of_forall fun n => ?_)
      simp only [evalP, map_mul, MvPolynomial.aeval_X]
      ring
  simpa only [norm_mul, norm_pow, Complex.norm_two, norm_zero] using hs.norm

end Secondgen.Admission
