import Spine.Bridges.O5_CompactSolenoidalCutoff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.LpSpace

/-! # O5 annular Fourier potentials

A smooth compactly supported spectrum with a gap at zero admits an
explicit antisymmetric potential. For a transverse spectrum, the
divergence of the inverse Fourier potential recovers the original
field, after taking real parts. For a general annular spectrum the
same construction implements the transverse Fourier projection.

This is the smooth spectral part of the density argument. It does NOT
claim that multiplying an arbitrary L² Fourier transform by an annular
cutoff makes it Schwartz. The separate approximation of an energy
field by smooth annular spectra and the time-dependent cross-test
calibration are not inferred from the potential identity alone.

The preceding compact potential cutoff gives actual real compact
smooth approximants to every such reconstructed field.
Source preparation only; no native compilation receipt.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter FourierTransform LineDeriv
open scoped ENNReal Topology SchwartzMap FourierTransform InnerProductSpace BigOperators ContDiff
open D3_QFB.EnergyPath

noncomputable section

abbrev ComplexSpectrum (d : ℕ) := 𝓢(Vec d,ℂ)

/-- Compact smooth spectra, with a genuine common gap at the origin. -/
structure AnnularSpectrum (d : ℕ) where
  field : Fin d → ComplexSpectrum d
  radius : ℝ
  radius_pos : 0 < radius
  gap : ∀ i ξ, ‖ξ‖ < radius → field i ξ = 0
  compact : ∀ i, HasCompactSupport (field i : Vec d → ℂ)

def freqSquare (d : ℕ) (ξ : Vec d) : ℝ :=
  ∑ j : Fin d, (ξ j)^2

theorem freqSquare_pos {d : ℕ} {ξ : Vec d} (hξ : ξ ≠ 0) :
    0 < freqSquare d ξ := by
  have hn : 0 ≤ freqSquare d ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_contra! h
  have hz : freqSquare d ξ = 0 := le_antisymm h hn
  apply hξ
  ext i
  have hi : (ξ i)^2 ≤ freqSquare d ξ :=
    Finset.single_le_sum (fun j _ => sq_nonneg (ξ j)) (Finset.mem_univ i)
  change ξ i = 0
  rw [hz] at hi
  nlinarith only [hi,sq_nonneg (ξ i)]

private def freqFactor : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem freqFactor_ne_zero : freqFactor ≠ 0 := by
  unfold freqFactor
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero

def longitudinal (d : ℕ) (F : AnnularSpectrum d) (ξ : Vec d) : ℂ :=
  ∑ j : Fin d, (ξ j : ℂ) * F.field j ξ

def annularPotentialFun (d : ℕ) (F : AnnularSpectrum d)
    (i j : Fin d) (ξ : Vec d) : ℂ :=
  ((ξ j : ℂ) * F.field i ξ - (ξ i : ℂ) * F.field j ξ) /
    (freqFactor * (freqSquare d ξ : ℂ))

theorem annularPotentialFun_gap (d : ℕ) (F : AnnularSpectrum d)
    (i j : Fin d) (ξ : Vec d) (h : ‖ξ‖ < F.radius) :
    annularPotentialFun d F i j ξ = 0 := by
  simp [annularPotentialFun,F.gap i ξ h,F.gap j ξ h]

theorem annularPotentialFun_skew (d : ℕ) (F : AnnularSpectrum d)
    (i j : Fin d) (ξ : Vec d) :
    annularPotentialFun d F i j ξ = -annularPotentialFun d F j i ξ := by
  unfold annularPotentialFun
  rw [← neg_div]
  congr 1
  ring

/-- Smoothness across zero follows from the actual spectral gap,
not a division by a vanishing frequency. -/
theorem annularPotentialFun_smooth (d : ℕ) (F : AnnularSpectrum d)
    (i j : Fin d) : ContDiff ℝ ∞ (annularPotentialFun d F i j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    have he : annularPotentialFun d F i j =ᶠ[𝓝 (0 : Vec d)] (fun _ => (0:ℂ)) := by
      filter_upwards [Metric.ball_mem_nhds (0:Vec d) F.radius_pos] with x hx
      exact annularPotentialFun_gap d F i j x (by simpa [Metric.mem_ball,dist_zero_right] using hx)
    exact (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq he
  have hcoord (k : Fin d) : ContDiff ℝ ∞ (fun x : Vec d => (x k : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj k : Vec d →L[ℝ] ℝ).contDiff
  have hs : ContDiff ℝ ∞ (freqSquare d) := by
    unfold freqSquare
    exact contDiff_sum fun k _ => (EuclideanSpace.proj k : Vec d →L[ℝ] ℝ).contDiff.pow 2
  have hnum := ((hcoord j).mul ((F.field i).smooth ∞)).sub
    ((hcoord i).mul ((F.field j).smooth ∞))
  have hden : ContDiff ℝ ∞ (fun x : Vec d => freqFactor * (freqSquare d x : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hs)
  have hden0 : freqFactor * (freqSquare d ξ : ℂ) ≠ 0 :=
    mul_ne_zero freqFactor_ne_zero (by exact_mod_cast (freqSquare_pos hξ).ne')
  exact hnum.contDiffAt.div hden.contDiffAt hden0

theorem annularPotentialFun_compact (d : ℕ) (F : AnnularSpectrum d)
    (i j : Fin d) : HasCompactSupport (annularPotentialFun d F i j) := by
  have hs : Function.support (annularPotentialFun d F i j) ⊆
      tsupport (F.field i : Vec d → ℂ) ∪ tsupport (F.field j : Vec d → ℂ) := by
    intro x hx
    by_contra hn
    have hi : F.field i x = 0 := by
      by_contra h
      exact hn (Or.inl (subset_closure h))
    have hj : F.field j x = 0 := by
      by_contra h
      exact hn (Or.inr (subset_closure h))
    exact hx (by simp [annularPotentialFun,hi,hj])
  exact ((F.compact i).union (F.compact j)).of_isClosed_subset isClosed_closure
    (closure_minimal hs (isClosed_closure.union isClosed_closure))

/-- The actual smooth compact spectral potential. -/
def annularPotential (d : ℕ) (F : AnnularSpectrum d) (i j : Fin d) :
    ComplexSpectrum d :=
  (annularPotentialFun_compact d F i j).toSchwartzMap
    (annularPotentialFun_smooth d F i j)

theorem annularPotential_skew (d : ℕ) (F : AnnularSpectrum d) (i j : Fin d) :
    annularPotential d F i j = -annularPotential d F j i := by
  ext ξ
  exact annularPotentialFun_skew d F i j ξ

/-- Explicit contraction of the potential symbol. The nonzero
frequency identity is just the transverse projection. At zero both
sides are zero because of the gap. -/
theorem annularPotential_contract (d : ℕ) (F : AnnularSpectrum d)
    (i : Fin d) (ξ : Vec d) :
    (∑ j : Fin d, freqFactor * (ξ j : ℂ) * annularPotential d F i j ξ) =
      F.field i ξ - (ξ i : ℂ) * longitudinal d F ξ / (freqSquare d ξ : ℂ) := by
  by_cases hξ : ξ = 0
  · subst ξ
    have h0 := F.gap i 0 (by simpa using F.radius_pos)
    simp [h0]
  have hS : (freqSquare d ξ : ℂ) ≠ 0 := by
    exact_mod_cast (freqSquare_pos hξ).ne'
  let S : ℂ := freqSquare d ξ
  have hsum : (∑ j : Fin d, (ξ j : ℂ)^2) = S := by
    simp [S,freqSquare,Complex.ofReal_sum]
  have hnum :
      (∑ j : Fin d, (ξ j : ℂ)^2 * F.field i ξ -
        (ξ i : ℂ) * ((ξ j : ℂ) * F.field j ξ)) =
        S * F.field i ξ - (ξ i : ℂ) * longitudinal d F ξ := by
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,hsum]
    rfl
  calc
    _ = ∑ j : Fin d, ((ξ j : ℂ)^2 * F.field i ξ -
          (ξ i : ℂ) * ((ξ j : ℂ) * F.field j ξ)) / S := by
        apply Finset.sum_congr rfl
        intro j _
        change freqFactor * (ξ j : ℂ) * annularPotentialFun d F i j ξ = _
        unfold annularPotentialFun
        dsimp [S]
        field_simp [hS,freqFactor_ne_zero]
        <;> ring
    _ = (S * F.field i ξ - (ξ i : ℂ) * longitudinal d F ξ) / S := by
      rw [← Finset.sum_div,hnum]
    _ = _ := by
      dsimp [S]
      field_simp [hS]
      <;> ring

/-- Multiplication by the exact Fourier symbol of the native coordinate
derivative. -/
def spectralDerivative (d : ℕ) (j : Fin d) (f : ComplexSpectrum d) :
    ComplexSpectrum d :=
  freqFactor • SchwartzMap.smulLeftCLM ℂ
    (fun ξ : Vec d => ⟪ξ,EuclideanSpace.single j 1⟫_ℝ) f

theorem spectralDerivative_apply (d : ℕ) (j : Fin d)
    (f : ComplexSpectrum d) (ξ : Vec d) :
    spectralDerivative d j f ξ = freqFactor * (ξ j : ℂ) * f ξ := by
  have ht : (fun x : Vec d => ⟪x,EuclideanSpace.single j 1⟫_ℝ).HasTemperateGrowth := by
    fun_prop
  simp [spectralDerivative,SchwartzMap.smulLeftCLM_apply_apply ht,
    EuclideanSpace.inner_single_right,smul_eq_mul,mul_assoc]

def projectedSpectrum (d : ℕ) (F : AnnularSpectrum d) (i : Fin d) :
    ComplexSpectrum d :=
  ∑ j, spectralDerivative d j (annularPotential d F i j)

theorem projectedSpectrum_apply (d : ℕ) (F : AnnularSpectrum d)
    (i : Fin d) (ξ : Vec d) :
    projectedSpectrum d F i ξ =
      F.field i ξ - (ξ i : ℂ) * longitudinal d F ξ / (freqSquare d ξ : ℂ) := by
  simpa only [projectedSpectrum,SchwartzMap.sum_apply,spectralDerivative_apply] using
    annularPotential_contract d F i ξ

theorem projectedSpectrum_eq_of_transverse (d : ℕ) (F : AnnularSpectrum d)
    (hF : ∀ ξ,longitudinal d F ξ = 0) (i : Fin d) :
    projectedSpectrum d F i = F.field i := by
  ext ξ
  rw [projectedSpectrum_apply,hF]
  simp

/-- Use the native Schwartz inverse Fourier map as a complex CLM so
finite sums and signs transport without further assumptions. -/
def inverseSpectrum (d : ℕ) : ComplexSpectrum d →L[ℂ] ComplexSpectrum d :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E:=Vec d))).comp
      (SchwartzMap.fourierTransformCLM ℂ)

theorem inverseSpectrum_apply (d : ℕ) (f : ComplexSpectrum d) :
    inverseSpectrum d f = 𝓕⁻ f := rfl

def realSpectrumPart (d : ℕ) : ComplexSpectrum d →L[ℝ] ScalarSchwartz d :=
  SchwartzMap.postcompCLM Complex.reCLM

/-- Real part commutes with the physical derivative. The Fourier
identity uses mathlib's inverse-transform directional derivative theorem. -/
theorem coordinateDerivative_realInverse (d : ℕ) (j : Fin d)
    (f : ComplexSpectrum d) :
    coordinateDerivative d j (realSpectrumPart d (inverseSpectrum d f)) =
      realSpectrumPart d (inverseSpectrum d (spectralDerivative d j f)) := by
  ext x
  let g : ComplexSpectrum d := inverseSpectrum d f
  let e : Vec d := EuclideanSpace.single j 1
  have hder := (Complex.reCLM.hasFDerivAt.comp x g.differentiableAt.hasFDerivAt).fderiv
  have hleft :
      coordinateDerivative d j (realSpectrumPart d g) x =
        Complex.reCLM (fderiv ℝ g x e) := by
    change fderiv ℝ (fun z => Complex.reCLM (g z)) x e = _
    rw [hder]
    rfl
  have hF := congrArg (fun h : ComplexSpectrum d => h x)
    (SchwartzMap.lineDerivOp_fourierInv_eq f e)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv] at hF
  change fderiv ℝ g x e = inverseSpectrum d (spectralDerivative d j f) x at hF
  rw [hleft,hF]
  rfl

def realAnnularPotential (d : ℕ) (F : AnnularSpectrum d)
    (i j : Fin d) : ScalarSchwartz d :=
  realSpectrumPart d (inverseSpectrum d (annularPotential d F i j))

theorem realAnnularPotential_skew (d : ℕ) (F : AnnularSpectrum d)
    (i j : Fin d) :
    realAnnularPotential d F i j = -realAnnularPotential d F j i := by
  unfold realAnnularPotential
  rw [annularPotential_skew d F i j,map_neg,map_neg]

/-- Recover precisely the inverse Fourier transverse projection. -/
theorem realAnnularPotential_reconstruct (d : ℕ) (F : AnnularSpectrum d)
    (i : Fin d) :
    potentialComponent d (realAnnularPotential d F) i =
      realSpectrumPart d (inverseSpectrum d (projectedSpectrum d F i)) := by
  unfold potentialComponent realAnnularPotential projectedSpectrum
  simp only [map_sum,coordinateDerivative_realInverse]

theorem realAnnularPotential_reconstruct_transverse (d : ℕ) (F : AnnularSpectrum d)
    (hF : ∀ ξ,longitudinal d F ξ = 0) (i : Fin d) :
    potentialComponent d (realAnnularPotential d F) i =
      realSpectrumPart d (inverseSpectrum d (F.field i)) := by
  rw [realAnnularPotential_reconstruct,projectedSpectrum_eq_of_transverse d F hF i]

/-- Exact compact support, solenoidality, and Schwartz convergence
for the reconstructed transverse field, using the earlier potential
cutoff module. This is the annular smooth-spectrum density stage. -/
theorem GGH_COMPACT_SOLENOIDAL_APPROX_OF_ANNULAR_SPECTRUM
    (d : ℕ) (F : AnnularSpectrum d) :
    ∃ U : ℕ → Fin d → ScalarSchwartz d,
      (∀ N i,HasCompactSupport (U N i : Vec d → ℝ)) ∧
      (∀ N x, ∑ i,coordinateDerivative d i (U N i) x = 0) ∧
      (∀ i,Tendsto (fun N => U N i) atTop
        (𝓝 (realSpectrumPart d (inverseSpectrum d (projectedSpectrum d F i))))) := by
  let A := realAnnularPotential d F
  refine ⟨fun N => potentialComponent d (cutoffPotential d N A),?_,?_,?_⟩
  · exact fun N i => cutoffPotential_component_compact d N A i
  · exact fun N x => cutoffPotential_divergence_zero d N A
      (realAnnularPotential_skew d F) x
  · intro i
    rw [← realAnnularPotential_reconstruct]
    exact cutoffPotential_component_tendsto d A i

#check @annularPotential_contract
#check @projectedSpectrum_eq_of_transverse
#check @realAnnularPotential_reconstruct_transverse
#check @GGH_COMPACT_SOLENOIDAL_APPROX_OF_ANNULAR_SPECTRUM

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
