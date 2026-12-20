import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Probes
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Unit
import Mathlib.NumberTheory.LSeries.Deriv

/-!
# WX-06. From integer error bounds to the exact sparse energy field

The L-series uses the cumulative error E n, shifted by one. The local
germ has a separate holomorphic correction for poles and sampling.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open LanglandsAssembly.GrandRHTaylorObstruction
open scoped Topology

theorem SquareRootError.abscissa {E : ℕ → ℂ} (h : SquareRootError E) :
    LSeries.abscissaOfAbsConv E ≤ ((3/2 : ℝ) : EReal) := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro y hy
  let ε := (y - 3/2) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr hy)
  obtain ⟨C, hC, hc⟩ := h.1 ε he
  obtain ⟨D, hD, hd⟩ := h.2 ε he
  let a := (1:ℝ)/2 + ε
  have ha : 0 < a := add_pos (by norm_num) he
  apply LSeriesSummable_of_le_const_mul_rpow (x := a+1)
  · rw [Complex.ofReal_re]
    dsimp [a, ε]
    linarith
  refine ⟨(C+D) * (2:ℝ)^a, ?_⟩
  intro n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  calc
    ‖E n‖ ≤ |(E n).re| + |(E n).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (C+D) * ((n:ℝ)+1)^a := by
      rw [add_mul]
      exact add_le_add (hc n) (hd n)
    _ ≤ (C+D) * (2*(n:ℝ))^a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (by linarith only [hn1]) ha.le) (add_nonneg hC hD)
    _ = _ := by
      rw [add_sub_cancel_right, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2)
        (Nat.cast_nonneg n), mul_assoc]

theorem analytic_cayley_disk :
    AnalyticOnNhd ℂ primeCayley (Metric.ball 0 1) := by
  suffices h : DifferentiableOn ℂ primeCayley (Metric.ball 0 1) from
    h.analyticOnNhd Metric.isOpen_ball
  intro w hw
  have hd : 1 - w ≠ 0 := by
    intro he
    have hh := sub_eq_zero.mp he
    rw [← hh] at hw
    simp at hw
  apply DifferentiableAt.differentiableWithinAt
  unfold primeCayley
  fun_prop (disch := assumption)

def sampledMellin (E : ℕ → ℂ) (w : ℂ) : ℂ :=
  LSeries E (primeCayley w + 1)

theorem SquareRootError.analytic {E : ℕ → ℂ} (h : SquareRootError E) :
    AnalyticOnNhd ℂ (sampledMellin E) (Metric.ball 0 1) := by
  intro w hw
  have hr := primeCayley_right (w := w)
    (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
  have he : (3/2:ℝ) < (primeCayley w + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hs := LSeries_analyticOnNhd E (primeCayley w + 1)
    (h.abscissa.trans_lt (EReal.coe_lt_coe_iff.mpr he))
  have hp : AnalyticAt ℂ (fun z => primeCayley z + 1) w :=
    (analytic_cayley_disk w hw).add (analyticAt_const (v := (1:ℂ)))
  exact hs.comp (f := fun z => primeCayley z + 1) hp

/-- The factor φ′ φ is fixed. The holomorphic part A includes the
difference between the continuous and sampled Mellin transforms. -/
def mellinSlope (E : ℕ → ℂ) (A : ℂ → ℂ) (w : ℂ) : ℂ :=
  A w - deriv primeCayley w * primeCayley w * sampledMellin E w

def MellinMatch (F : ℂ → ℂ) (E : ℕ → ℂ) : Prop :=
  ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧
    deriv F =ᶠ[𝓝 (0 : ℂ)] F * mellinSlope E A

/-- Only the center identity is required. In particular there is no
division by the continued function away from that neighborhood. -/
theorem MellinMatch.disk_nonzero {F : ℂ → ℂ} {E : ℕ → ℂ}
    (hm : MellinMatch F E) (he : SquareRootError E)
    (hf : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (h0 : F 0 ≠ 0) :
    ∀ w : ℂ, ‖w‖ < 1 → F w ≠ 0 := by
  obtain ⟨A, ha, germ⟩ := hm
  have hg : AnalyticOnNhd ℂ (mellinSlope E A) (Metric.ball 0 1) := by
    intro w hw
    exact (ha w hw).sub (((analytic_cayley_disk.deriv w hw).mul
      (analytic_cayley_disk w hw)).mul (he.analytic w hw))
  have ode := hf.deriv.eqOn_of_preconnected_of_eventuallyEq (hf.mul hg)
    (convex_ball (0 : ℂ) (1 : ℝ)).isPreconnected
    (show (0 : ℂ) ∈ Metric.ball 0 1 by simp) germ
  intro w hw
  exact analyticODE_zeroFree F _ 1 one_pos hf hg h0 ode w
    (by simpa only [Metric.mem_ball, dist_zero_right] using hw)

variable {S : AutomorphicData}

def centeredPrime (S : AutomorphicData) (d : S.Datum) (M : ℕ → ℂ) (X : ℕ) : ℂ :=
  (∑ n ∈ Finset.Icc 2 X, S.vonMangoldt d n) - M X

theorem sparseEnergy_of_squareRootError (P : PrimeCayleyContinuationInputs S)
    (d : S.Datum) {M : ℕ → ℂ}
    (hm : MellinMatch (P.continuation.regularized d) (centeredPrime S d M))
    (he : SquareRootError (centeredPrime S d M)) :
    SparseEnergy (finitePrimeLaguerre S d) :=
  (sparseEnergy_iff_disk_nonzero P d).mpr
    (hm.disk_nonzero he (P.continuation.analytic d) (P.continuation.centerNonzero d))

end Secondgen.Admission.OddURH.WX06

end
