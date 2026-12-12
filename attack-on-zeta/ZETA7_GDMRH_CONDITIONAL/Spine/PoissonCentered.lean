import LanglandsAssembly.AHVRPNTSharpCutoffClosure
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Independent centered-complex-response bridge.
The arithmetic response and zero multiplicities are the literal existing
AHVRPNTSharpCutoff definitions. The real Poisson and multiplicity
identification hypotheses below are intermediate obligations to be
supplied by the recovered FULL_AHVR witness, not new research axioms.
No Hadamard-factorization hypothesis or extra summability assumption.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Topology BigOperators

namespace Zeta7GDMRH

open LanglandsAssembly.AHVRPNTSharpCutoff

/-- Two holomorphic functions with identical real parts agree after
matching at one point of a connected open domain. -/
theorem eqOn_of_equal_realPart
    {U : Set ℂ} {f g : ℂ → ℂ} {c : ℂ}
    (ho : IsOpen U) (hp : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hc : c ∈ U) (hfg : f c = g c)
    (hre : ∀ z ∈ U, (f z).re = (g z).re) : EqOn f g U := by
  let h : ℂ → ℂ := fun z => f z - g z
  have hh : DifferentiableOn ℂ h U := hf.sub hg
  have hreal (z : ℂ) (hz : z ∈ U) : (h z).re = 0 := by
    change (f z - g z).re = 0
    rw [Complex.sub_re, hre z hz, sub_self]
  have hnorm (z : ℂ) (hz : z ∈ U) : ‖Complex.exp (h z)‖ = 1 := by
    rw [Complex.norm_exp, hreal z hz, Real.exp_zero]
  have hm : IsMaxOn (norm ∘ fun z => Complex.exp (h z)) U c := by
    apply isMaxOn_iff.mpr
    intro z hz
    change ‖Complex.exp (h z)‖ ≤ ‖Complex.exp (h c)‖
    rw [hnorm z hz, hnorm c hc]
  have hexp := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    hp ho hh.cexp hc hm
  have hd : EqOn (deriv h) 0 U := by
    intro z hz
    have hev : (fun _ : ℂ => Complex.exp (h c)) =ᶠ[𝓝 z]
        (fun y : ℂ => Complex.exp (h y)) := by
      filter_upwards [ho.mem_nhds hz] with y hy
      exact (hexp hy).symm
    have hdexp := (hh.differentiableAt (ho.mem_nhds hz)).hasDerivAt.cexp
    have hdconst := hdexp.congr_of_eventuallyEq hev
    have hz0 := hdconst.unique (hasDerivAt_const z (Complex.exp (h c)))
    change deriv h z = 0
    exact (mul_eq_zero.mp hz0).resolve_left (Complex.exp_ne_zero _)
  have hc0 : h c = 0 := sub_eq_zero.mpr hfg
  intro z hz
  have he := ho.is_const_of_deriv_eq_zero hp hh hd hz hc
  exact sub_eq_zero.mp (he.trans hc0)

private theorem poissonCritical_re (t : ℝ) : (criticalPoint t).re = 1 / 2 := by
  simp [criticalPoint, Complex.mul_re]

private theorem poissonCritical_im (t : ℝ) : (criticalPoint t).im = t := by
  simp [criticalPoint, Complex.mul_im]

def realPoissonKernel (s : ℂ) (t : ℝ) : ℝ :=
  ((s - criticalPoint t)⁻¹).re

theorem realPoissonKernel_coordinates (s : ℂ) (t : ℝ) :
    realPoissonKernel s t =
      (s.re - 1 / 2) / ((s.im - t) ^ 2 + (s.re - 1 / 2) ^ 2) := by
  rw [realPoissonKernel, Complex.inv_re, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, poissonCritical_re, poissonCritical_im]
  congr 1 <;> ring

theorem realPoissonKernel_two (t : ℝ) :
    realPoissonKernel (2 : ℂ) t = (3 / 2 : ℝ) / ‖(2 : ℂ) - criticalPoint t‖ ^ 2 := by
  rw [realPoissonKernel, Complex.inv_re, ← Complex.sq_norm,
    Complex.sub_re, poissonCritical_re]
  norm_num

def weightedPoissonTerm (w : ℝ → ℝ) (s : ℂ) (t : ℝ) : ℝ :=
  w t * realPoissonKernel s t

def weightedCenteredTerm (w : ℝ → ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  (w t : ℂ) * ((s - criticalPoint t)⁻¹ - ((2 : ℂ) - criticalPoint t)⁻¹)

def weightedCenteredSeries (w : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∑' t : ℝ, weightedCenteredTerm w s t

/-- Explicit reference domination. The complete complex centered term is
controlled by a positive Poisson term at the SINGLE reference point 2.
This removes a separate zero-counting/summability obligation once the
actual multiplicity Poisson identity is obtained. -/
theorem weightedCenteredTerm_norm_le
    (w : ℝ → ℝ) (hw : ∀ t, 0 ≤ w t) (s : ℂ) (t A δ : ℝ)
    (hδ : 0 < δ) (hA : ‖(2 : ℂ) - s‖ ≤ A)
    (hs : δ ≤ s.re - 1 / 2) :
    ‖weightedCenteredTerm w s t‖ ≤
      ((2 / 3 : ℝ) * A * (1 + A / δ)) * weightedPoissonTerm w 2 t := by
  let ρ := criticalPoint t
  have hr : ρ.re = 1 / 2 := poissonCritical_re t
  have hu : δ ≤ ‖s - ρ‖ := by
    have h := Complex.re_le_norm (s - ρ)
    rw [Complex.sub_re, hr] at h
    exact hs.trans h
  have hu_pos : 0 < ‖s - ρ‖ := hδ.trans_le hu
  have hv_re : ((2 : ℂ) - ρ).re = 3 / 2 := by
    rw [Complex.sub_re, hr]
    norm_num
  have hv_pos : 0 < ‖(2 : ℂ) - ρ‖ := by
    have h := Complex.re_le_norm ((2 : ℂ) - ρ)
    rw [hv_re] at h
    linarith
  have hu0 : s - ρ ≠ 0 := norm_pos_iff.mp hu_pos
  have hv0 : (2 : ℂ) - ρ ≠ 0 := norm_pos_iff.mp hv_pos
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  have hA' : A ≤ A / δ * ‖s - ρ‖ := by
    calc
      A = A / δ * δ := by field_simp [hδ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (div_nonneg hA0 hδ.le)
  have hratio : ‖(2 : ℂ) - ρ‖ / ‖s - ρ‖ ≤ 1 + A / δ := by
    apply (div_le_iff₀ hu_pos).mpr
    calc
      _ = ‖((2 : ℂ) - s) + (s - ρ)‖ := by congr 1; ring
      _ ≤ ‖(2 : ℂ) - s‖ + ‖s - ρ‖ := norm_add_le _ _
      _ ≤ A + ‖s - ρ‖ := add_le_add hA le_rfl
      _ ≤ _ := by linarith [hA']
  have he : (s - ρ)⁻¹ - ((2 : ℂ) - ρ)⁻¹ =
      ((2 : ℂ) - s) / ((s - ρ) * ((2 : ℂ) - ρ)) := by
    field_simp [hu0, hv0] <;> ring
  have hP : weightedPoissonTerm w 2 t =
      w t * ((3 / 2 : ℝ) / ‖(2 : ℂ) - ρ‖ ^ 2) := by
    rw [weightedPoissonTerm, realPoissonKernel_two]
  have hP0 : 0 ≤ weightedPoissonTerm w 2 t := by
    rw [hP]
    exact mul_nonneg (hw t) (div_nonneg (by norm_num) (sq_nonneg _))
  calc
    ‖weightedCenteredTerm w s t‖ =
        w t * (‖(2 : ℂ) - s‖ / (‖s - ρ‖ * ‖(2 : ℂ) - ρ‖)) := by
      change ‖(w t : ℂ) * ((s - ρ)⁻¹ - ((2 : ℂ) - ρ)⁻¹)‖ = _
      rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hw t), norm_div, norm_mul]
    _ = ((2 / 3 : ℝ) * ‖(2 : ℂ) - s‖ *
          (‖(2 : ℂ) - ρ‖ / ‖s - ρ‖)) * weightedPoissonTerm w 2 t := by
      rw [hP]
      field_simp [hu_pos.ne', hv_pos.ne'] <;> ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hP0
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2 / 3)
      exact mul_le_mul hA hratio
        (div_nonneg (norm_nonneg _) hu_pos.le) hA0

theorem weightedCenteredTerm_summable
    (w : ℝ → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hP : Summable (weightedPoissonTerm w 2))
    (s : ℂ) (hs : s ∈ rightDomain) :
    Summable (weightedCenteredTerm w s) := by
  change (1 / 2 : ℝ) < s.re at hs
  let δ := s.re - 1 / 2
  let A := ‖(2 : ℂ) - s‖
  have hd : 0 < δ := sub_pos.mpr hs
  apply (hP.mul_left ((2 / 3 : ℝ) * A * (1 + A / δ))).of_norm_bounded
  intro t
  exact weightedCenteredTerm_norm_le w hw s t A δ hd le_rfl le_rfl

private theorem weightedCenteredTerm_differentiableAt
    (w : ℝ → ℝ) (t : ℝ) (s : ℂ) (hs : s ∈ rightDomain) :
    DifferentiableAt ℂ (fun z => weightedCenteredTerm w z t) s := by
  have hn : s - criticalPoint t ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [Complex.sub_re, poissonCritical_re, Complex.zero_re] at hr
    change (1 / 2 : ℝ) < s.re at hs
    linarith
  have hsub : DifferentiableAt ℂ (fun z : ℂ => z - criticalPoint t) s :=
    differentiableAt_id.sub (differentiableAt_const (criticalPoint t))
  have hi : DifferentiableAt ℂ (fun z : ℂ => (z - criticalPoint t)⁻¹) s :=
    hsub.inv hn
  have hdiff := hi.sub (differentiableAt_const (((2 : ℂ) - criticalPoint t)⁻¹))
  exact hdiff.const_mul (w t : ℂ)

/-- Normal convergence on every smaller ball in the right half-plane,
derived only from the positive reference sum. -/
theorem weightedCenteredSeries_differentiableOn
    (w : ℝ → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hP : Summable (weightedPoissonTerm w 2)) :
    DifferentiableOn ℂ (weightedCenteredSeries w) rightDomain := by
  intro s hs
  have hs' : (1 / 2 : ℝ) < s.re := hs
  let δ : ℝ := (s.re - 1 / 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let A := ‖(2 : ℂ) - s‖ + δ
  have hmargin (z : ℂ) (hz : z ∈ ball s δ) : δ ≤ z.re - 1 / 2 := by
    have hdist : ‖z - s‖ < δ := by
      simpa only [mem_ball, dist_eq_norm] using hz
    have hr := (abs_lt.mp ((Complex.abs_re_le_norm (z - s)).trans_lt hdist)).1
    rw [Complex.sub_re] at hr
    dsimp [δ] at hr ⊢
    linarith
  have hbound (z : ℂ) (hz : z ∈ ball s δ) : ‖(2 : ℂ) - z‖ ≤ A := by
    have hdist : ‖z - s‖ < δ := by
      simpa only [mem_ball, dist_eq_norm] using hz
    calc
      _ = ‖((2 : ℂ) - s) + (s - z)‖ := by congr 1; ring
      _ ≤ ‖(2 : ℂ) - s‖ + ‖s - z‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_sub_rev s z]
        exact add_le_add le_rfl hdist.le
  have hlocal : DifferentiableOn ℂ (weightedCenteredSeries w) (ball s δ) := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (u := fun t => ((2 / 3 : ℝ) * A * (1 + A / δ)) * weightedPoissonTerm w 2 t)
      (hP.mul_left _)
    · intro t z hz
      have hz' : z ∈ rightDomain := by
        change (1 / 2 : ℝ) < z.re
        linarith [hmargin z hz]
      exact (weightedCenteredTerm_differentiableAt w t z hz').differentiableWithinAt
    · exact isOpen_ball
    · intro t z hz
      exact weightedCenteredTerm_norm_le w hw z t A δ hδ (hbound z hz) (hmargin z hz)
  exact (hlocal.differentiableAt (ball_mem_nhds s hδ)).differentiableWithinAt

private theorem weightedCenteredTerm_re (w : ℝ → ℝ) (s : ℂ) (t : ℝ) :
    (weightedCenteredTerm w s t).re =
      weightedPoissonTerm w s t - weightedPoissonTerm w 2 t := by
  simp only [weightedCenteredTerm, weightedPoissonTerm, realPoissonKernel,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.sub_re, mul_sub]

/-- Centered complex response from an actual weighted real Poisson law.
The conclusion includes HasSum, not merely equality of default tsums.
No zero-growth estimate, Hadamard factorization, or new hypothesis on
absolute summability is required beyond the supplied Poisson law. -/
theorem centeredResponse_hasSum_of_poisson
    (D : ℂ → ℂ) (w : ℝ → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hD : DifferentiableOn ℂ D rightDomain)
    (hP : ∀ s ∈ rightDomain, HasSum (weightedPoissonTerm w s) (D s).re) :
    ∀ s ∈ rightDomain, HasSum (weightedCenteredTerm w s) (D s - D 2) := by
  have h2 : (2 : ℂ) ∈ rightDomain := by norm_num [rightDomain]
  have hP2 := hP 2 h2
  have hR := weightedCenteredSeries_differentiableOn w hw hP2.summable
  have hsum (s : ℂ) (hs : s ∈ rightDomain) :
      HasSum (weightedCenteredTerm w s) (weightedCenteredSeries w s) :=
    (weightedCenteredTerm_summable w hw hP2.summable s hs).hasSum
  have hre (s : ℂ) (hs : s ∈ rightDomain) :
      (D s - D 2).re = (weightedCenteredSeries w s).re := by
    have hreal : HasSum
        (fun t => weightedPoissonTerm w s t - weightedPoissonTerm w 2 t)
        (weightedCenteredSeries w s).re := by
      apply (Complex.hasSum_re (hsum s hs)).congr_fun
      intro t
      exact (weightedCenteredTerm_re w s t).symm
    rw [Complex.sub_re]
    exact ((hP s hs).sub hP2).tsum_eq.symm.trans hreal.tsum_eq
  have hz : weightedCenteredSeries w 2 = 0 := by
    simp [weightedCenteredSeries, weightedCenteredTerm]
  have hEq : EqOn (fun s => D s - D 2) (weightedCenteredSeries w) rightDomain :=
    eqOn_of_equal_realPart rightDomain_open rightDomain_preconnected
      (hD.sub (differentiable_const _).differentiableOn) hR h2
      (by rw [sub_self, hz]) hre
  intro s hs
  have hsEq : D s - D 2 = weightedCenteredSeries w s := hEq hs
  rw [hsEq]
  exact hsum s hs

/-- Push forward the occurrence-indexed Poisson sum along the spectral
ordinate map. The fiber multiplicities are exact (including repeats). -/
theorem weightedPoisson_hasSum_of_occurrenceFibers
    {ι : Type} (γ : ι → ℝ) (w : ℝ → ℝ)
    (hcount : ∀ t, w t = ∑' i : ι, if γ i = t then (1 : ℝ) else 0)
    (s : ℂ) (v : ℝ)
    (hs : HasSum (fun i => realPoissonKernel s (γ i)) v) :
    HasSum (weightedPoissonTerm w s) v := by
  classical
  apply (hs.tsum_fiberwise γ).congr_fun
  intro t
  change w t * realPoissonKernel s t = _
  symm
  rw [hcount t, ← tsum_mul_right]
  refine (tsum_subtype (γ ⁻¹' {t}) (fun i : ι => realPoissonKernel s (γ i))).trans ?_
  apply tsum_congr
  intro i
  by_cases hi : γ i = t <;> simp [Set.indicator, hi]

def actualCompletedResponse {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  deriv (completion χ) s / completion χ s

def actualPoissonWeight {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ :=
  LanglandsAssembly.AHVRPNTSharpCutoff.multiplicity χ t

/-- Exact source interface for the real AHVR occurrence law and its
analytic zero multiplicities. Both are proved in the historical donor
from CharacterWitness; their import/normalization is still pending.
This is a receiver predicate, not an additional admitted CX. -/
def ActualMultiplicityPoisson {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ s ∈ rightDomain,
    HasSum (weightedPoissonTerm (actualPoissonWeight χ) s)
      (actualCompletedResponse χ s).re

theorem actualMultiplicityPoisson_of_occurrenceFibers
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {ι : Type} (γ : ι → ℝ)
    (hP : ∀ τ a : ℝ, 0 < a →
      HasSum (fun i => a / ((τ - γ i) ^ 2 + a ^ 2))
        (actualCompletedResponse χ (point a τ)).re)
    (hcount : ∀ t, (LanglandsAssembly.AHVRPNTSharpCutoff.multiplicity χ t : ℝ) =
      ∑' i : ι, if γ i = t then (1 : ℝ) else 0) :
    ActualMultiplicityPoisson χ := by
  intro s hs
  have hr : (1 / 2 : ℝ) < s.re := hs
  have he : point (s.re - 1 / 2) s.im = s := by
    apply Complex.ext
    · change 1 / 2 + (s.re - 1 / 2) = s.re
      ring
    · rfl
  have h := hP s.im (s.re - 1 / 2) (sub_pos.mpr hr)
  rw [he] at h
  apply weightedPoisson_hasSum_of_occurrenceFibers γ (actualPoissonWeight χ) hcount
  apply h.congr_fun
  intro i
  exact realPoissonKernel_coordinates s (γ i)

/-- Literal completed-character logarithmic derivative, centered at 2,
and the actual multiplicity-indexed complex resolvent. The displayed
premises are upstream theorem obligations; the result must not be used
to replace FULL_AHVR or Dedekind RH with additional final axioms. -/
theorem completedResponse_centered_of_actualPoisson
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hnz : ∀ s ∈ rightDomain, completion χ s ≠ 0)
    (hP : ActualMultiplicityPoisson χ) :
    ∀ s ∈ rightDomain,
      HasSum (fun t : ℝ => (LanglandsAssembly.AHVRPNTSharpCutoff.multiplicity χ t : ℂ) *
        ((s - criticalPoint t)⁻¹ - ((2 : ℂ) - criticalPoint t)⁻¹))
        (actualCompletedResponse χ s - actualCompletedResponse χ 2) := by
  have hd : DifferentiableOn ℂ (actualCompletedResponse χ) rightDomain := by
    unfold actualCompletedResponse
    exact (completion_differentiable χ).deriv.differentiableOn.div
      (completion_differentiable χ).differentiableOn hnz
  intro s hs
  have h := centeredResponse_hasSum_of_poisson (actualCompletedResponse χ)
    (actualPoissonWeight χ) (fun t => Nat.cast_nonneg _) hd hP s hs
  refine h.congr_fun ?_
  intro t
  simp only [weightedCenteredTerm, actualPoissonWeight, Complex.ofReal_natCast]

#check eqOn_of_equal_realPart
#print axioms eqOn_of_equal_realPart
#check centeredResponse_hasSum_of_poisson
#print axioms centeredResponse_hasSum_of_poisson
#check actualMultiplicityPoisson_of_occurrenceFibers
#print axioms actualMultiplicityPoisson_of_occurrenceFibers
#check completedResponse_centered_of_actualPoisson
#print axioms completedResponse_centered_of_actualPoisson

end Zeta7GDMRH
