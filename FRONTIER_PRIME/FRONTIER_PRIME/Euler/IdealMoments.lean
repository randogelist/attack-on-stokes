import FRONTIER_PRIME.Euler.MomentLaw
import FRONTIER_PRIME.Euler.IdealSeries

/-! Each ideal of positive norm contributes a unit mass at the negative
logarithm of its norm. Distinct ideals of equal norm contribute separately. -/

namespace FrontierPrime.Expanded
open MeasureTheory NumberField
set_option autoImplicit false

private theorem ideal_exp_term {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    (Real.exp (x * -Real.log (n : ℝ)) : ℂ) =
      LSeries.term (fun _ => 1) (x : ℂ) n := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [LSeries.term_of_ne_zero hn, one_div, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow hp.le, Real.rpow_def_of_pos hp, mul_neg,
    mul_comm x, Real.exp_neg, Complex.ofReal_inv]

theorem ideal_moments (K : Type) [Field K] [NumberField K] :
    MomentLaw (fun x : ℝ => NumberField.dedekindZeta K x) := by
  let ι := {I : Ideal (𝓞 K) // Ideal.absNorm I ≠ 0}
  let t : ι → ℝ := fun I => -Real.log (Ideal.absNorm I.val : ℝ)
  have hsum (x : ℝ) (hx : 2 ≤ x) :
      HasSum (fun I : ι => (Real.exp (x * t I) : ℂ)) (NumberField.dedekindZeta K x) := by
    have hr : 1 < (x : ℂ).re := by rw [Complex.ofReal_re]; linarith
    have hz (I : Ideal (𝓞 K)) (h : I ∉ Set.range (fun J : ι => J.val)) :
        EP.weight K x I = 0 := by
      have hn : Ideal.absNorm I = 0 := by
        by_contra hn
        exact h ⟨⟨I, hn⟩, rfl⟩
      rw [EP.weight, hn, LSeries.term_zero]
    have hs := (Function.Injective.hasSum_iff (g := fun I : ι => I.val)
      (f := EP.weight K x) Subtype.val_injective hz).mpr (EP.hasSum_weight K (z := x) hr)
    exact hs.congr_fun (fun I => ideal_exp_term I.property x)
  have hreal (x : ℝ) (hx : 2 ≤ x) : Summable (fun I : ι => Real.exp (x * t I)) :=
    Complex.summable_ofReal.mp (hsum x hx).summable
  -- The summands at 2 are strictly positive, so their support is all of ι.
  letI : Countable ι := Set.countable_univ_iff.mp
    ((hreal 2 le_rfl).countable_support.mono (fun I _ => (Real.exp_pos (2 * t I)).ne'))
  let μ : ι → Measure ℝ := fun I => Measure.dirac (t I)
  refine ⟨Measure.sum μ, ?_, ?_⟩
  · unfold μ
    infer_instance
  intro x hx
  have hi : Integrable (fun y : ℝ => Real.exp (x * y)) (Measure.sum μ) := by
    refine integrable_sum_measure ?_ ?_
    · intro I
      unfold μ
      exact integrable_dirac (by simp)
    · simpa only [μ, integral_dirac] using (hreal x hx).norm
  refine ⟨hi, ?_⟩
  rw [integral_sum_measure hi]
  simp only [μ, integral_dirac, Complex.ofReal_tsum]
  exact (hsum x hx).tsum_eq

end FrontierPrime.Expanded
