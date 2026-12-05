import LanglandsAssembly.GrandRHAxiomTransport

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped BigOperators

namespace LanglandsAssembly
namespace GrandRHCayleyGeometry

open GrandRHArithmeticSkeleton GrandRHAxiomTransport

/-!
# Exact Cayley readout and the zeroth HVR normalization obstruction

These lemmas depend on the previously compiled arithmetic skeleton and
historical transport, not on the pending density, AAUR or Taylor modules.
No new custom axiom or change to the original statistic is introduced.
-/

/-- Inverse of the fixed Cayley map s=3+5w/(1-w). -/
def inversePrimeCayley (s : ℂ) : ℂ :=
  (s - 3) / (s + 2)

theorem inversePrimeCayley_denominator_ne (s : ℂ)
    (hs : (1 : ℝ) / 2 < s.re) : s + 2 ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num [Complex.add_re] at hr
  linarith

theorem inversePrimeCayley_normSq_gap (s : ℂ) :
    Complex.normSq (s + 2) - Complex.normSq (s - 3) =
      10 * s.re - 5 := by
  simp [Complex.normSq_apply] <;> ring

/-- Every point strictly right of the critical line has an inverse
Cayley coordinate strictly inside the unit disk. -/
theorem inversePrimeCayley_norm_lt_one (s : ℂ)
    (hs : (1 : ℝ) / 2 < s.re) : ‖inversePrimeCayley s‖ < 1 := by
  have hd := inversePrimeCayley_denominator_ne s hs
  have hp : 0 < Complex.normSq (s + 2) := Complex.normSq_pos.mpr hd
  have hlt : Complex.normSq (s - 3) < Complex.normSq (s + 2) := by
    linarith [inversePrimeCayley_normSq_gap s]
  have hw : Complex.normSq (inversePrimeCayley s) < 1 := by
    rw [inversePrimeCayley, Complex.normSq_div]
    exact (div_lt_one₀ hp).mpr hlt
  rw [Complex.normSq_eq_norm_sq] at hw
  by_contra! hb
  nlinarith only [hw, hb, sq_nonneg (‖inversePrimeCayley s‖ - 1)]

theorem primeCayley_inverse (s : ℂ) (hs : (1 : ℝ) / 2 < s.re) :
    primeCayley (inversePrimeCayley s) = s := by
  have hd := inversePrimeCayley_denominator_ne s hs
  have h1 : 1 - (s - 3) / (s + 2) = (5 : ℂ) / (s + 2) := by
    field_simp [hd] <;> ring
  unfold primeCayley inversePrimeCayley
  rw [h1]
  field_simp [hd] <;> ring

/-- The right-half zero readout used by CayleyAnalyticData is already
a consequence of the registered definitions. Only the holomorphic
extension and nonzero center remain analytic inputs. -/
theorem rightZeroReadout_native (A : AutomorphicData) (D : A.Datum)
    (ρ : ℂ) (hz : NontrivialZero A D ρ)
    (hr : (1 : ℝ) / 2 < ρ.re) :
    ∃ w : ℂ, ‖w‖ < 1 ∧ regularizedL A D (primeCayley w) = 0 := by
  refine ⟨inversePrimeCayley ρ, inversePrimeCayley_norm_lt_one ρ hr, ?_⟩
  rw [primeCayley_inverse ρ hr]
  unfold regularizedL
  rw [hz.2.2, mul_zero]

/-! The raw normalized Hausdorff moment lift is not valid for a
pole-free datum with constant pole factor. -/

theorem primeCutoff_zero : primeCutoff 0 = 1 := by
  simp [primeCutoff]

theorem finitePrimeLaguerre_zero_eq_pole (A : AutomorphicData) (D : A.Datum) :
    finitePrimeLaguerre A D 0 = poleTaylorCoefficient A D 0 := by
  unfold finitePrimeLaguerre
  rw [primeCutoff_zero]
  have hempty : Finset.Icc (2 : ℕ) 1 = ∅ := by decide
  rw [hempty]
  simp

theorem finitePrimeLaguerre_zero_of_constantPoleFactor
    (A : AutomorphicData) (D : A.Datum) (q : ℂ)
    (hq : ∀ s : ℂ, A.poleFactor D s = q) :
    finitePrimeLaguerre A D 0 = 0 := by
  rw [finitePrimeLaguerre_zero_eq_pole]
  unfold poleTaylorCoefficient poleLogDerivative
  have he : (fun v : ℂ => A.poleFactor D (primeCayley v)) =
      (fun _ : ℂ => q) := funext (fun v => hq (primeCayley v))
  rw [he]
  simp

theorem hvrNormalizedMoment_zero (H : HVRPositiveResolvent) :
    H.actualNormalizedMoment 0 = 1 := by
  letI : IsProbabilityMeasure H.sigma := H.probability
  rw [← H.moments 0]
  simp [integral_const, Measure.real, measure_univ]

/-- In particular, a raw equality of every finite prime-Laguerre
coefficient to a probability-normalized HVR moment is impossible
for this datum. Positive-order complex weighted moments with a free
zeroth mass are not affected by the obstruction. -/
theorem no_raw_normalized_moment_lift_at_constantPoleFactor
    (A : AutomorphicData) (D : A.Datum) (q : ℂ)
    (hq : ∀ s : ℂ, A.poleFactor D s = q)
    (H : HVRPositiveResolvent) :
    ¬ (∀ k : ℕ, finitePrimeLaguerre A D k =
      (H.actualNormalizedMoment k : ℂ)) := by
  intro hl
  have he := hl 0
  rw [finitePrimeLaguerre_zero_of_constantPoleFactor A D q hq,
    hvrNormalizedMoment_zero H] at he
  norm_num at he

end GrandRHCayleyGeometry
end LanglandsAssembly
