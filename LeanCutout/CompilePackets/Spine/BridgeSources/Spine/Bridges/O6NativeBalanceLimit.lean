import Spine.Bridges.O6PrefixExhaustion
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# O6: signed critical balance and subsequential limit action

Two proof edges for the existing O6 receiver. The finite-cutoff scalar
energy balance is integrated exactly after division by the critical
energy plus viscosity squared. Only an upper cap on the *signed*
cumulative production is required, not the integral of its positive
part. This allows time cancellation.

The second edge uses Fatou on the nonnegative physical action density.
It separates the integral-limit argument from construction of the actual
same-original-trace Leray--Hopf limit. No probability estimate on nonlinear
evolution, global weak compactness theorem, or final O6 closure is assumed
to follow merely from these scalar and measure-theoretic lemmas.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.O6NativeBalanceLimit

open MeasureTheory Set Filter
open scoped ENNReal Topology Interval
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM O6PrefixExhaustion

noncomputable section

section Signed

def logEnergy (ν : ℝ) (Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.log (ν^2 + Y t) - Real.log (ν^2)

def dissRate (ν : ℝ) (Y Z : ℝ → ℝ) (t : ℝ) : ℝ :=
  Z t / (ν^2 + Y t)

def excessRate (ν : ℝ) (Y Z P : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 * P t - ν * Z t) / (ν^2 + Y t)

theorem logEnergy_eq {ν : ℝ} (hν : 0 < ν)
    (Y : ℝ → ℝ) (t : ℝ) (hy : 0 ≤ Y t) :
    logEnergy ν Y t = Real.log (1 + Y t / ν^2) := by
  unfold logEnergy
  rw [← Real.log_div (add_pos_of_pos_of_nonneg (pow_pos hν 2) hy).ne'
    (pow_ne_zero _ hν.ne')]
  congr 1
  field_simp [hν.ne'] <;> ring

private theorem denominator_pos {ν H : ℝ} (hν : 0 < ν)
    (Y : ℝ → ℝ) (hy : ∀ t ∈ Icc 0 H, 0 ≤ Y t)
    (t : ℝ) (ht : t ∈ Icc 0 H) : 0 < ν^2 + Y t :=
  add_pos_of_pos_of_nonneg (pow_pos hν 2) (hy t ht)

theorem dissRate_continuousOn {ν H : ℝ} (hν : 0 < ν)
    (Y Z : ℝ → ℝ) (hy : ∀ t ∈ Icc 0 H, 0 ≤ Y t)
    (hY : ContinuousOn Y (Icc 0 H)) (hZ : ContinuousOn Z (Icc 0 H)) :
    ContinuousOn (dissRate ν Y Z) (Icc 0 H) := by
  exact hZ.div (continuousOn_const.add hY)
    (fun t ht => (denominator_pos hν Y hy t ht).ne')

theorem excessRate_continuousOn {ν H : ℝ} (hν : 0 < ν)
    (Y Z P : ℝ → ℝ) (hy : ∀ t ∈ Icc 0 H, 0 ≤ Y t)
    (hY : ContinuousOn Y (Icc 0 H)) (hZ : ContinuousOn Z (Icc 0 H))
    (hP : ContinuousOn P (Icc 0 H)) :
    ContinuousOn (excessRate ν Y Z P) (Icc 0 H) := by
  exact ((continuousOn_const.mul hP).sub (continuousOn_const.mul hZ)).div
    (continuousOn_const.add hY) (fun t ht => (denominator_pos hν Y hy t ht).ne')

/-- Exact normalized energy identity. The only differential input is the
signed critical balance of the finite-cutoff path. -/
theorem signed_logarithmic_balance {ν H : ℝ} (hν : 0 < ν)
    (Y Z P : ℝ → ℝ)
    (hy : ∀ t ∈ Icc 0 H, 0 ≤ Y t)
    (hY : ContinuousOn Y (Icc 0 H)) (hZ : ContinuousOn Z (Icc 0 H))
    (hP : ContinuousOn P (Icc 0 H))
    (rate : ∀ t ∈ Ioo 0 H,
      HasDerivAt Y (2 * P t - 2 * ν * Z t) t)
    (t : ℝ) (ht : t ∈ Icc 0 H) :
    logEnergy ν Y t + ν * (∫ r in Icc 0 t, dissRate ν Y Z r) =
      logEnergy ν Y 0 + (∫ r in Icc 0 t, excessRate ν Y Z P r) := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
  have hD := (dissRate_continuousOn hν Y Z hy hY hZ).mono hsub
  have hR := (excessRate_continuousOn hν Y Z P hy hY hZ hP).mono hsub
  have hL : ContinuousOn (logEnergy ν Y) (Icc 0 t) :=
    (((continuousOn_const.add hY).log
      (fun r hr => (denominator_pos hν Y hy r hr).ne')).sub
        continuousOn_const).mono hsub
  have hd (r : ℝ) (hr : r ∈ Ioo 0 t) :
      HasDerivAt (logEnergy ν Y)
        (excessRate ν Y Z P r - ν * dissRate ν Y Z r) r := by
    have hrH : r ∈ Ioo 0 H := ⟨hr.1, hr.2.trans_le ht.2⟩
    have hp := denominator_pos hν Y hy r ⟨hrH.1.le, hrH.2.le⟩
    have deriv := (((hasDerivAt_const r (ν^2)).add (rate r hrH)).log hp.ne').sub_const
      (Real.log (ν^2))
    have hscalar : (2 * P r - 2 * ν * Z r) / (ν^2 + Y r) =
        excessRate ν Y Z P r - ν * dissRate ν Y Z r := by
      unfold excessRate dissRate
      ring
    simpa only [zero_add, logEnergy, hscalar] using deriv
  have hF : ContinuousOn (fun r => excessRate ν Y Z P r - ν * dissRate ν Y Z r)
      (Icc 0 t) := hR.sub (continuousOn_const.mul hD)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hL hd
    (hF.intervalIntegrable_of_Icc (μ := volume) ht.1)
  rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc] at heq
  have hiR : IntegrableOn (excessRate ν Y Z P) (Icc 0 t) :=
    hR.integrableOn_compact isCompact_Icc
  have hiD : IntegrableOn (fun r => ν * dissRate ν Y Z r) (Icc 0 t) :=
    (continuousOn_const.mul hD).integrableOn_compact isCompact_Icc
  rw [integral_sub hiR hiD, integral_const_mul] at heq
  linarith only [heq]

/-- Every upper bound for the signed cumulative excess gives the
logarithmic action estimate. No sign hypothesis on P, no total
variation estimate, and no exponential probability moment is needed. -/
theorem action_bound_of_signed_excess {ν H R : ℝ}
    (hν : 0 < ν) (hH : 0 ≤ H)
    (Y Z P F : ℝ → ℝ)
    (hy : ∀ t ∈ Icc 0 H, 0 ≤ Y t)
    (hz : ∀ t ∈ Icc 0 H, 0 ≤ Z t)
    (hY : ContinuousOn Y (Icc 0 H)) (hZ : ContinuousOn Z (Icc 0 H))
    (hP : ContinuousOn P (Icc 0 H))
    (rate : ∀ t ∈ Ioo 0 H, HasDerivAt Y (2 * P t - 2 * ν * Z t) t)
    (mid : ∀ t ∈ Icc 0 H, F t ≤ Y t * Z t)
    (cap : ∀ t ∈ Icc 0 H, (∫ r in Icc 0 t, excessRate ν Y Z P r) ≤ R) :
    (∫⁻ t in Icc 0 H, ENNReal.ofReal (F t / ν^3)) ≤
      ENNReal.ofReal (Real.exp (2 * (logEnergy ν Y 0 + R)) * (logEnergy ν Y 0 + R)) := by
  have hpos (t : ℝ) (ht : t ∈ Icc 0 H) : 0 ≤ logEnergy ν Y t := by
    rw [logEnergy_eq hν Y t (hy t ht)]
    apply Real.log_nonneg
    linarith [div_nonneg (hy t ht) (sq_nonneg ν)]
  have hdnonneg (t : ℝ) (ht : t ∈ Icc 0 H) :
      0 ≤ ∫ r in Icc 0 t, dissRate ν Y Z r := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hrH : r ∈ Icc 0 H := ⟨hr.1, hr.2.trans ht.2⟩
    exact div_nonneg (hz r hrH) (denominator_pos hν Y hy r hrH).le
  have hbound (t : ℝ) (ht : t ∈ Icc 0 H) :
      logEnergy ν Y t + ν * (∫ r in Icc 0 t, dissRate ν Y Z r) ≤
        logEnergy ν Y 0 + R := by
    rw [signed_logarithmic_balance hν Y Z P hy hY hZ hP rate t ht]
    exact add_le_add_left (cap t ht) _
  apply logarithmic_action_bound hν Y Z F hy hz mid
  · intro t ht
    rw [← logEnergy_eq hν Y t (hy t ht)]
    exact (le_add_of_nonneg_right (mul_nonneg hν.le (hdnonneg t ht))).trans
      (hbound t ht)
  · exact (dissRate_continuousOn hν Y Z hy hY hZ).integrableOn_compact isCompact_Icc
  · have hh : H ∈ Icc (0 : ℝ) H := ⟨hH, le_rfl⟩
    exact (le_add_of_nonneg_left (hpos H hh)).trans (hbound H hh)

end Signed

section Limit

variable {α : Type*} [MeasurableSpace α]

/-- Fatou along a bounded sequence of nonnegative densities. The bound
retains infinity and holds without integrability of a signed surrogate. -/
theorem lintegral_le_of_bounded_liminf (μ : Measure α)
    (f : ℕ → α → ℝ≥0∞) (g : α → ℝ≥0∞) (K : ℝ≥0∞)
    (hf : ∀ j, AEMeasurable (f j) μ)
    (hB : ∀ j, (∫⁻ t, f j t ∂μ) ≤ K)
    (hlim : ∀ᵐ t ∂μ, g t ≤ liminf (fun j => f j t) atTop) :
    (∫⁻ t, g t ∂μ) ≤ K := by
  calc
    _ ≤ ∫⁻ t, liminf (fun j => f j t) atTop ∂μ := lintegral_mono_ae hlim
    _ ≤ liminf (fun j => ∫⁻ t, f j t ∂μ) atTop := lintegral_liminf_le' hf
    _ ≤ K := by
      rw [liminf_eq_iSup_iInf_of_nat]
      exact iSup_le (fun n => iInf_le_of_le n (iInf_le_of_le (le_refl n) (hB n)))

end Limit

section Physical

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω)
variable {S : Type*} [MeasurableSpace S]

/-- The nonnegative integrand in the actual native GGH action. -/
def density (mid : Field M → ℝ≥0∞) (ν : ℝ) (u : ℝ → Field M) (t : ℝ) : ℝ≥0∞ :=
  (mid (u t))^2 / ENNReal.ofReal (ν^3)

/-- The physical limit input, with no action conclusion built into it.
For every cofinal family of cutoffs a further cofinal family supplies a
global native weak path from the original datum and pointwise-a.e.
lower semicontinuity of the physical action density on the slab.
The construction of this path and spectral lower semicontinuity remain
PDE obligations; the integral budget is derived below. -/
def NativeLimit (datum : S → Field M) (mid : Field M → ℝ≥0∞)
    (ν : ℝ) (v : ℕ → S → ℝ → Field M) : Prop :=
  ∀ (a : S) (n : ℕ) (φ : ℕ → ℕ), (∀ i, i ≤ φ i) →
    ∃ (ψ : ℕ → ℕ), (∀ i, i ≤ ψ i) ∧
      ∃ p : LHPath M ν (datum a),
        ∀ᵐ t ∂volume.restrict (Icc 0 (horizon n)),
          density M mid ν p.1 t ≤
            liminf (fun j => density M mid ν (v (φ (ψ j)) a) t) atTop

/-- Derive the actual native O6 prefix-realization contract by extracting
one bounded cofinal family and retaining its action bound under Fatou.
The limit may depend on the datum and the integer horizon. -/
theorem prefixRealization_of_nativeLimit
    (datum : S → Field M) (mid : Field M → ℝ≥0∞)
    (ν : ℝ) (v : ℕ → S → ℝ → Field M)
    (measurableDensity : ∀ (a : S) (n j : ℕ),
      AEMeasurable (density M mid ν (v j a)) (volume.restrict (Icc 0 (horizon n))))
    (lim : NativeLimit M datum mid ν v) :
    PrefixRealization M datum mid ν v := by
  classical
  intro a n k h
  choose φ hφ hb using h
  obtain ⟨ψ, _, p, hp⟩ := lim a n φ hφ
  refine ⟨p, ?_⟩
  let f := fun j => density M mid ν (v (φ (ψ j)) a)
  have hB (j : ℕ) : (∫⁻ t in Icc 0 (horizon n), f j t) ≤ (k : ℝ≥0∞) :=
    hb (ψ j)
  exact lintegral_le_of_bounded_liminf (volume.restrict (Icc 0 (horizon n)))
    f (density M mid ν p.1) (k : ℝ≥0∞)
    (fun j => measurableDensity a n (φ (ψ j))) hB hp

/-- Compose the improved compactness receiver with the fixed-law cofinal
probability theorem in O6PrefixExhaustion. No escape hypothesis or
uniform all-cutoff bound is required. -/
theorem O6_PREFIX_CONTROL_OF_NATIVE_LIMIT_AND_TIGHTNESS
    (μ : Measure S) [IsProbabilityMeasure μ] (datum : S → Field M)
    (mid : Field M → ℝ≥0∞) (ν : ℝ) (v : ℕ → S → ℝ → Field M)
    (measurableDensity : ∀ (a : S) (n j : ℕ),
      AEMeasurable (density M mid ν (v j a)) (volume.restrict (Icc 0 (horizon n))))
    (lim : NativeLimit M datum mid ν v)
    (ht : ∀ n, CofinalTight μ (cutoffBudget M mid ν v n)) :
    ∀ᵐ a ∂μ, ∀ n : ℕ, ∃ p : LHPath M ν (datum a),
      action M mid ν p.1 (Icc 0 (horizon n)) < ⊤ :=
  O6_PREFIX_CONTROL_OF_COFINAL_TIGHTNESS M μ datum mid ν v
    (prefixRealization_of_nativeLimit M datum mid ν v measurableDensity lim) ht

end Physical

#check @signed_logarithmic_balance
#check @action_bound_of_signed_excess
#check @lintegral_le_of_bounded_liminf
#check @prefixRealization_of_nativeLimit
#check @O6_PREFIX_CONTROL_OF_NATIVE_LIMIT_AND_TIGHTNESS

end
end AttackOnStokes.Bridges.O6NativeBalanceLimit
