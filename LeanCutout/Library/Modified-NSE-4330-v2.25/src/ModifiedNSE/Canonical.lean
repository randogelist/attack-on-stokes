import ModifiedNSE.Fourier
import ModifiedNSE.Native
import SingularClosure.CanonicalGalerkin
import SingularClosure.GalerkinEnergyIntegral

/-! The native three-dimensional approximation uses the actual solutions of the
projected ODE. One analytic estimate on smooth windows suffices for the
finite-cutoff criterion. The finite-time blow-up alternative comes from the
native maximal-front theorem. -/

set_option autoImplicit false
open Set SingularClosure MethbokeAddon.WeakFouriermanB
open scoped ENNReal

namespace ModifiedNSE
noncomputable section

def canonicalCoefficients (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a) :
    Family 3 :=
  fun N t => (canonicalGalerkinSolution ν hν a ha N).coeff t

/-- Approximation of the physical square-gradient charge on every compact
interval strictly below the lifetime. This is the analytic input to the
Galerkin result. It makes no assertion about global existence. -/
def SmoothWindowApproximation (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a)
    (u : Velocity) (τ : ℝ≥0∞) : Prop :=
  ∀ H : ℝ, 0 ≤ H → ENNReal.ofReal H < τ →
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ N : ℕ, n ≤ N →
      ∀ t : ℝ, 0 ≤ t → t ≤ H →
        |coefficientDissipation N ((canonicalGalerkinSolution ν hν a ha N).coeff t) -
          Native.sliceFourierCharge (u t)| ≤ ε

theorem canonicalWindowInputs (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a)
    (u : Velocity) (p : Pressure) (τ : ℝ≥0∞) (F : MaximalClassicalFront ν a u p τ)
    (approximation : SmoothWindowApproximation ν hν a ha u τ) :
    WindowInputs cutoffModes (canonicalCoefficients ν hν a ha)
      (fun t => Native.sliceFourierCharge (u t)) τ where
  cutoff_bounded := by
    intro N H _
    let g := canonicalGalerkinSolution ν hν a ha N
    have hc : ContinuousOn (fun t => coefficientDissipation N (g.coeff t)) (Icc 0 H) :=
      g.coefficientDissipation_continuousOn.mono (fun _ ht => ht.1)
    obtain ⟨K, hK⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) H)).bddAbove_image hc
    refine ⟨K, ?_⟩
    intro t ht htH
    rw [spectralSquare_three_eq_dissipation]
    exact hK (mem_image_of_mem _ (show t ∈ Icc (0 : ℝ) H from ⟨ht, htH⟩))
  smooth_bounded := by
    intro H hH hbefore
    obtain ⟨K, hK⟩ := (Native.frontFourierBound_iff ν hν a u p τ F H hH).mpr hbefore
    exact ⟨K, fun t ht htH => hK t ⟨ht, htH⟩ ((ENNReal.ofReal_le_ofReal htH).trans_lt hbefore)⟩
  convergence := by
    intro H hH hbefore ε hε
    obtain ⟨n, hn⟩ := approximation H hH hbefore ε hε
    refine ⟨n, ?_⟩
    intro N hN t ht htH
    rw [spectralSquare_three_eq_dissipation]
    exact hn N hN t ht htH
  barrier := by
    intro hfinite K
    by_contra h
    have hbound : Native.FrontFourierBound u τ τ.toReal := by
      refine ⟨K, ?_⟩
      intro t ht hlt
      exact le_of_not_gt (fun hlarge => h ⟨t, ht.1, hlt, hlarge⟩)
    have hbad := (Native.frontFourierBound_iff ν hν a u p τ F τ.toReal
      ENNReal.toReal_nonneg).mp hbound
    rw [ENNReal.ofReal_toReal hfinite.ne] at hbad
    exact (lt_irrefl τ) hbad

def CanonicalFourierFinite (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a) : Prop :=
  FourierFinite cutoffModes (canonicalCoefficients ν hν a ha)

theorem regular3_iff_canonicalFourierFinite (ν : ℝ) (hν : 0 < ν)
    (a : Field) (ha : SmoothSigmaZero a) (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (F : MaximalClassicalFront ν a u p τ)
    (approximation : SmoothWindowApproximation ν hν a ha u τ) :
    Native.Regular3 ν a ↔ CanonicalFourierFinite ν hν a ha :=
  (Native.regular3_iff_lifetime_top ν hν a u p τ F).trans
    (fourierFinite_iff_global (canonicalWindowInputs ν hν a ha u p τ F approximation)).symm

theorem regular3_iff_canonicalQFBPeak (ν : ℝ) (hν : 0 < ν)
    (a : Field) (ha : SmoothSigmaZero a) (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (F : MaximalClassicalFront ν a u p τ)
    (approximation : SmoothWindowApproximation ν hν a ha u τ) :
    Native.Regular3 ν a ↔ CofinalPeakBound cutoffModes (canonicalCoefficients ν hν a ha)
      (QuasiFeffermanB.cutoff (criticalL2Representative a) ν) := by
  let H := QuasiFeffermanB.cutoff (criticalL2Representative a) ν
  have hH : 0 ≤ H := QuasiFeffermanB.CUTOFF_NONNEG (criticalL2Representative a) hν
  have front := Native.frontFourierBound_iff ν hν a u p τ F H hH
  have gal := cofinalPeakBound_iff_before
    (canonicalWindowInputs ν hν a ha u p τ F approximation) H hH
  exact (Native.regular3_iff_frontFourierBound ν hν a u p τ F).trans (front.trans gal.symm)

/-- The literal extended-real liminf of the supremum of the canonical
cutoff Fourier sums, at the native datum-dependent horizon. -/
theorem regular3_iff_liminfQFB (ν : ℝ) (hν : 0 < ν)
    (a : Field) (ha : SmoothSigmaZero a) (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (F : MaximalClassicalFront ν a u p τ)
    (approximation : SmoothWindowApproximation ν hν a ha u τ) :
    Native.Regular3 ν a ↔
      Filter.atTop.liminf (windowPeak cutoffModes (canonicalCoefficients ν hν a ha)
        (QuasiFeffermanB.cutoff (criticalL2Representative a) ν)) < ⊤ :=
  (regular3_iff_canonicalQFBPeak ν hν a ha u p τ F approximation).trans
    (cofinalPeakBound_iff_liminf_lt_top _)

theorem canonical_liminf_lt_top_iff_before (ν : ℝ) (hν : 0 < ν)
    (a : Field) (ha : SmoothSigmaZero a) (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (F : MaximalClassicalFront ν a u p τ)
    (approximation : SmoothWindowApproximation ν hν a ha u τ) (H : ℝ) (hH : 0 ≤ H) :
    Filter.atTop.liminf (windowPeak cutoffModes (canonicalCoefficients ν hν a ha) H) < ⊤ ↔
      ENNReal.ofReal H < τ :=
  liminf_peak_lt_top_iff_before (canonicalWindowInputs ν hν a ha u p τ F approximation) H hH

end
end ModifiedNSE
