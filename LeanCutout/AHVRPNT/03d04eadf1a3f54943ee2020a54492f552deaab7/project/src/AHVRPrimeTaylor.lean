import AHVRPrimeGerm
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! An ordered-limit prime-power reconstruction. The prime cutoff tends to
infinity on a neighborhood of 2+it first. Its genuine Euler germ there gives
the Taylor coefficients used to approach the critical line. -/

noncomputable section

open Filter Set
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction

def taylorCenter (t : ℝ) : ℂ := ⟨2, t⟩

/-- Only values of this total function in Re(z)>1 enter the Taylor data. -/
def eulerGermValue {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  limUnder atTop (fun X : ℕ => completionCorrection χ z - correctedPrimeSum χ X z)

theorem eulerGermValue_eq_response {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) {z : ℂ} (hz : 1 < z.re) :
    eulerGermValue χ z = characterResponse χ z :=
  (correctedResponse_tendsto_euler χ hp hz).limUnder_eq

theorem eulerGerm_iteratedDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (t : ℝ) (n : ℕ) :
    iteratedDeriv n (eulerGermValue χ) (taylorCenter t) =
      iteratedDeriv n (characterResponse χ) (taylorCenter t) := by
  have ho : IsOpen {z : ℂ | 1 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hc : taylorCenter t ∈ {z : ℂ | 1 < z.re} := by
    change (1 : ℝ) < 2
    norm_num
  apply Filter.EventuallyEq.iteratedDeriv_eq n
  filter_upwards [ho.mem_nhds hc] with z hz using eulerGermValue_eq_response χ hp hz

/-- An explicit Taylor term formed from the corrected Euler-prime germ. -/
def taylorPrimeTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (a t : ℝ) (n : ℕ) : ℂ :=
  ((chart a t - taylorCenter t) ^ n / (n.factorial : ℂ)) *
    iteratedDeriv n (eulerGermValue χ) (taylorCenter t)

def taylorPrimeResponse {q : ℕ} (χ : DirichletCharacter ℂ q) (a t : ℝ) : ℂ :=
  ∑' n : ℕ, taylorPrimeTerm χ a t n

/-- The disk centered at 2+it of radius 3/2 reaches every offset 0<a<3. -/
theorem hasSum_taylorPrimeResponse {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (t : ℝ) {a : ℝ}
    (ha : 0 < a) (ha' : a < 3) :
    HasSum (taylorPrimeTerm χ a t) (characterResponse χ (chart a t)) := by
  have hd : DifferentiableOn ℂ (characterResponse χ) (Metric.ball (taylorCenter t) (3/2)) := by
    intro z hz
    have hb := mem_ball_iff_norm.mp hz
    have hleft := (Complex.abs_re_le_norm (z - taylorCenter t)).trans_lt hb
    change |z.re - 2| < 3/2 at hleft
    have hs : (1/2 : ℝ) < z.re := by linarith only [(abs_lt.mp hleft).1]
    have h := (Character.completion_differentiable χ).analyticAt z
    exact (h.deriv.div h (Character.completion_ne_zero_right χ hs)).differentiableAt.differentiableWithinAt
  have hz : chart a t ∈ Metric.ball (taylorCenter t) (3/2) := by
    rw [mem_ball_iff_norm]
    have he : chart a t - taylorCenter t = ((1/2 + a - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [chart, taylorCenter]
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith only [ha, ha']
  apply (Complex.hasSum_taylorSeries_on_ball hd hz).congr_fun
  intro n
  simp only [taylorPrimeTerm, eulerGerm_iteratedDeriv χ hp, smul_eq_mul, div_eq_mul_inv]
  ring

theorem taylorPrimeResponse_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (t : ℝ) {a : ℝ}
    (ha : 0 < a) (ha' : a < 3) :
    taylorPrimeResponse χ a t = characterResponse χ (chart a t) :=
  (hasSum_taylorPrimeResponse χ hp t ha ha').tsum_eq

end AHVR.PrimeReconstruction

namespace AHVR

open PrimeReconstruction

/-- First the normalized prime cutoffs define the Euler germ, then its Taylor
series is summed, then the positive width shrinks. No boundary tail estimate
for a single finite prime sum is required in this order of limits. -/
theorem zeroCountingMeasure_from_taylorPrimePowers_of_witness
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    {ι : Type} {γ : ι → ℝ} (w : CharacterWitness χ ι γ) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => weightedStatistic (fun t => (taylorPrimeResponse χ (width X) t).re) f)
      atTop (𝓝 (zeroStatistic χ f)) := by
  apply (zeroStatistic_from_logDerivative χ w f).congr'
  filter_upwards [width_eventually_pos,
    width_tendsto_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 3 by norm_num))] with X h0 h3
  have ht : (fun t => (taylorPrimeResponse χ (width X) t).re) = exactResponse χ X := by
    funext t
    exact congrArg Complex.re (taylorPrimeResponse_eq χ hp t h0 h3)
  rw [ht]

theorem zeroCountingMeasure_from_taylorPrimePowers (hAHVR : ArithmeticHilbertVectorResolvent)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => weightedStatistic (fun t => (taylorPrimeResponse χ (width X) t).re) f)
      atTop (𝓝 (zeroStatistic χ f)) := by
  obtain ⟨ι, γ, w⟩ := hAHVR q χ hp
  exact zeroCountingMeasure_from_taylorPrimePowers_of_witness χ hp w f

theorem principal_zeroCountingMeasure_from_taylorPrimePowers (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => weightedStatistic
      (fun t => (taylorPrimeResponse (1 : DirichletCharacter ℂ 1) (width X) t).re) f)
      atTop (𝓝 (zeroStatistic (1 : DirichletCharacter ℂ 1) f)) :=
  zeroCountingMeasure_from_taylorPrimePowers_of_witness _
    DirichletCharacter.isPrimitive_one_level_one principal_character_ahvr f

end AHVR
