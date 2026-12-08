import MasterPackage.UniversalHVRDirichletBoundaryInputs_uncompiled
import LanglandsAssembly.AHVRPNTOnlyCompletionBridgeClosure
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Analytic.IsolatedZeros

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace MasterPackage.UniversalHVRLiteralDirichletClosure

open LanglandsAssembly
open LanglandsAssembly.AHVRPNTSharpCutoff
open LanglandsAssembly.AHVRPNTOnlyCompletionBridgeClosure
open MasterPackage.UniversalAHVRPNTAbelBoundary
open MasterPackage.UniversalHVRDirichletBoundaryInputs

/-!
# Literal pole-aware Dirichlet Euler readout

Source-only candidate. This receiver uses the uncompleted entire
nonprincipal L-function and the pole-removed principal function.
Archimedean factors need not be differentiated. The existing
primitive completion bridge supplies reflection of strip zeros.

The only intended nonstandard arithmetic premise is the explicit
literal SharpReconstruction of each primitive character. The proof
does not invoke the historical ahvrpntUnconditional declaration.
The upstream Gaussian and Abel modules also remain uncompiled.

This endpoint does NOT transfer Dirichlet GRH to all number fields
or to the universal automorphic family.
-/

abbrev principalEntire : ℂ → ℂ :=
  DirichletCharacter.LFunctionTrivChar₁ 1

theorem principalEntire_one : principalEntire 1 = 1 := by
  simp [principalEntire, DirichletCharacter.LFunctionTrivChar₁]

theorem principalEntire_eq_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    principalEntire s = (s - 1) * riemannZeta s := by
  rw [principalEntire, DirichletCharacter.LFunctionTrivChar₁,
    Function.update_of_ne hs]
  simp only [DirichletCharacter.LFunctionTrivChar,
    DirichletCharacter.LFunction_modOne_eq]

theorem principalEntire_differentiable : Differentiable ℂ principalEntire :=
  DirichletCharacter.differentiable_LFunctionTrivChar₁ 1

theorem principalEntire_deriv_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    deriv principalEntire s =
      (s - 1) * deriv riemannZeta s + riemannZeta s := by
  simpa only [principalEntire, DirichletCharacter.LFunctionTrivChar,
    DirichletCharacter.LFunction_modOne_eq] using
    (DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs)

def principalCorrection (s : ℂ) : ℂ :=
  1 - dslope principalEntire 1 s

theorem principalCorrection_eq_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    principalCorrection s = 1 / (s - 1) - (riemannZeta s - 1) := by
  have hn : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hd := sub_smul_dslope principalEntire (1 : ℂ) s
  rw [smul_eq_mul, principalEntire_one, principalEntire_eq_of_ne_one hs] at hd
  have he : dslope principalEntire 1 s =
      riemannZeta s - 1 / (s - 1) := by
    apply mul_left_cancel₀ hn
    calc
      _ = (s - 1) * riemannZeta s - 1 := hd
      _ = _ := by field_simp [hn] <;> ring
  unfold principalCorrection
  rw [he]
  ring

theorem principalCorrection_at_one :
    principalCorrection 1 = 1 - deriv principalEntire 1 := by
  rw [principalCorrection, dslope_same]

/-- The singularity at one is removed by the actual divided difference,
not by assuming analyticity of a formally cancelled meromorphic term. -/
theorem principalCorrection_analyticAt (s : ℂ) :
    AnalyticAt ℂ principalCorrection s := by
  by_cases hs : s = 1
  · subst s
    obtain ⟨p, hp⟩ := principalEntire_differentiable.analyticAt 1
    exact analyticAt_const.sub hp.has_fpower_series_dslope_fslope.analyticAt
  · have hζ := (differentiableAt_riemannZeta hs).analyticAt
    have hg : AnalyticAt ℂ
        (fun z : ℂ => 1 / (z - 1) - (riemannZeta z - 1)) s :=
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const)
        (sub_ne_zero.mpr hs)).sub (hζ.sub analyticAt_const)
    apply hg.congr
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
    exact (principalCorrection_eq_of_ne_one hz).symm

theorem primitive_nonprincipal_of_level_ne_one
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hq : q ≠ 1) : χ ≠ 1 := by
  intro hχ
  subst χ
  have hc := (DirichletCharacter.isPrimitive_def _).mp hp
  rw [DirichletCharacter.conductor_one] at hc
  exact hq hc.symm

def regularizedDirichlet {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if q = 1 then principalEntire else DirichletCharacter.LFunction χ

def actualCorrection (q : ℕ) : ℂ → ℂ :=
  if q = 1 then principalCorrection else fun _ => 0

theorem actualCorrection_analytic (q : ℕ) :
    AnalyticOnNhd ℂ (actualCorrection q) rightDomain := by
  intro s _
  by_cases hq : q = 1
  · simpa only [actualCorrection, if_pos hq] using principalCorrection_analyticAt s
  · simp only [actualCorrection, if_neg hq]
    exact analyticAt_const

theorem regularizedDirichlet_entire
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    Differentiable ℂ (regularizedDirichlet χ) := by
  by_cases hq : q = 1
  · simpa only [regularizedDirichlet, if_pos hq] using principalEntire_differentiable
  · simp only [regularizedDirichlet, if_neg hq]
    exact DirichletCharacter.differentiable_LFunction
      (primitive_nonprincipal_of_level_ne_one χ hp hq)

theorem regularizedDirichlet_nonzero_euler
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : 1 < s.re) : regularizedDirichlet χ s ≠ 0 := by
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at hs
  by_cases hq : q = 1
  · simp only [regularizedDirichlet, if_pos hq]
    rw [principalEntire_eq_of_ne_one hs1]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_one_lt_re hs)
  · simp only [regularizedDirichlet, if_neg hq]
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hs1) hs.le

theorem regularizedDirichlet_anchor
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (b : ℝ) (hb : 0 ≤ b) : regularizedDirichlet χ (2 + (b : ℂ)) ≠ 0 := by
  apply regularizedDirichlet_nonzero_euler
  norm_num [Complex.add_re] <;> linarith

/-- All prefix limits start at n=2; the n=0 term is zero and
the n=1 constant contribution is removed explicitly. -/
theorem dirichletPrefix_eq_LSeries_tail (c : ℕ → ℂ) (m : ℕ) (s : ℂ) :
    dirichletPrefix c m s =
      ∑ j ∈ Finset.range m, LSeries.term c s (j + 2) := by
  unfold dirichletPrefix
  apply Finset.sum_congr rfl
  intro j _
  rw [dirichletKernel_eq_cpow,
    LSeries.term_of_ne_zero (show j + 2 ≠ 0 by omega),
    Complex.cpow_neg, div_eq_mul_inv]

theorem rawDirichletPrefix_tendsto
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun m => dirichletPrefix (twistCoeff χ) m s) atTop
      (𝓝 (-deriv (DirichletCharacter.LFunction χ) s /
        DirichletCharacter.LFunction χ s)) := by
  have hsum : LSeriesSummable (twistCoeff χ) s :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have hvalue : LSeries (twistCoeff χ) s =
      -deriv (DirichletCharacter.LFunction χ) s /
        DirichletCharacter.LFunction χ s := by
    rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  have hfull := hsum.LSeriesHasSum
  change HasSum (LSeries.term (twistCoeff χ) s)
    (LSeries (twistCoeff χ) s) at hfull
  rw [hvalue] at hfull
  have htail := (hasSum_nat_add_iff' (f := LSeries.term (twistCoeff χ) s) 2).2 hfull
  have hhead : (∑ j ∈ Finset.range 2, LSeries.term (twistCoeff χ) s j) = 0 := by
    norm_num [Finset.sum_range_succ, LSeries.term_of_ne_zero, twistCoeff]
  rw [hhead, sub_zero] at htail
  simpa only [dirichletPrefix_eq_LSeries_tail] using htail.tendsto_sum_nat

theorem constantDirichletPrefix_tendsto (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun m => dirichletPrefix (fun _ => 1) m s) atTop
      (𝓝 (riemannZeta s - 1)) := by
  have hfull : HasSum (LSeries.term (fun _ => 1) s) (riemannZeta s) :=
    LSeriesHasSum_one hs
  have htail := (hasSum_nat_add_iff' (f := LSeries.term (fun _ => 1) s) 2).2 hfull
  have hhead : (∑ j ∈ Finset.range 2, LSeries.term (fun _ => 1) s j) = 1 := by
    norm_num [Finset.sum_range_succ, LSeries.term_of_ne_zero]
  rw [hhead] at htail
  simpa only [dirichletPrefix_eq_LSeries_tail] using htail.tendsto_sum_nat

theorem correctedDirichletPrefix_tendsto
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun m => dirichletPrefix (correctedCoeff χ) m s) atTop
      (𝓝 (-deriv (DirichletCharacter.LFunction χ) s /
        DirichletCharacter.LFunction χ s -
        (if q = 1 then riemannZeta s - 1 else 0))) := by
  by_cases hq : q = 1
  · have he (m : ℕ) : dirichletPrefix (correctedCoeff χ) m s =
        dirichletPrefix (twistCoeff χ) m s - dirichletPrefix (fun _ => 1) m s := by
      simp only [dirichletPrefix, correctedCoeff, if_pos hq, sub_mul, Finset.sum_sub_distrib]
    simpa only [he, if_pos hq] using
      (rawDirichletPrefix_tendsto χ s hs).sub (constantDirichletPrefix_tendsto s hs)
  · simpa only [correctedCoeff, if_neg hq, sub_zero] using rawDirichletPrefix_tendsto χ s hs

/-- Exact literal Euler identity for the corrected prefix and the
actual pole-aware L-function. The pole correction is entire. -/
theorem LITERAL_CORRECTED_EULER_IDENTITY
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun m => (actualCorrection q s -
      dirichletPrefix (correctedCoeff χ) m s) * regularizedDirichlet χ s)
      atTop (𝓝 (deriv (regularizedDirichlet χ) s)) := by
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at hs
  have hL : DirichletCharacter.LFunction χ s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hs1) hs.le
  have ht := ((tendsto_const_nhds :
      Tendsto (fun _ : ℕ => actualCorrection q s) atTop
        (𝓝 (actualCorrection q s))).sub
      (correctedDirichletPrefix_tendsto χ s hs)).mul
    (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => regularizedDirichlet χ s) atTop
        (𝓝 (regularizedDirichlet χ s)))
  have he : (actualCorrection q s -
      (-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s -
        (if q = 1 then riemannZeta s - 1 else 0))) * regularizedDirichlet χ s =
      deriv (regularizedDirichlet χ) s := by
    by_cases hq : q = 1
    · subst q
      simp only [actualCorrection, regularizedDirichlet, if_pos rfl,
        DirichletCharacter.LFunction_modOne_eq] at hL ⊢
      rw [principalCorrection_eq_of_ne_one hs1, principalEntire_eq_of_ne_one hs1,
        principalEntire_deriv_of_ne_one hs1]
      field_simp [sub_ne_zero.mpr hs1, hL] <;> ring
    · simp only [actualCorrection, regularizedDirichlet, if_neg hq, sub_zero]
      field_simp [hL] <;> ring
  rwa [he] at ht

theorem LITERAL_AHVRPNT_RIGHT_ZERO_EXCLUSION
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hSharp : SharpReconstruction χ) :
    ∀ z : ℂ, (1 / 2 : ℝ) < z.re → regularizedDirichlet χ z ≠ 0 :=
  ZERO_EXCLUSION_OF_AHVRPNT_CORRECTED_EULER q χ hp hSharp
    (regularizedDirichlet χ) (actualCorrection q)
    (regularizedDirichlet_entire χ hp) (regularizedDirichlet_anchor χ)
    (actualCorrection_analytic q) (LITERAL_CORRECTED_EULER_IDENTITY χ)

theorem L_zero_to_regularized_zero
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : s ≠ 1) (hz : DirichletCharacter.LFunction χ s = 0) :
    regularizedDirichlet χ s = 0 := by
  by_cases hq : q = 1
  · subst q
    simp only [regularizedDirichlet, if_pos rfl]
    rw [DirichletCharacter.LFunction_modOne_eq] at hz
    rw [principalEntire_eq_of_ne_one hs, hz, mul_zero]
  · simpa only [regularizedDirichlet, if_neg hq] using hz

/-- The reverse strip-zero readout uses the same standard completion
as the existing bridge. It requires no assumption about zeros. -/
theorem L_zero_of_completion_zero_in_strip
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : completion χ s = 0) : DirichletCharacter.LFunction χ s = 0 := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at h0
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at h1
  classical
  by_cases hq : q = 1
  · subst q
    have hχ : χ = 1 := DirichletCharacter.level_one χ
    simp only [completion, if_pos hχ] at hz
    rw [entireRiemannXi_eq_completedRiemannZeta hs0 hs1] at hz
    have hfactor : (1 / 2 : ℂ) * s * (s - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hs0) (sub_ne_zero.mpr hs1)
    have hZ := (mul_eq_zero.mp hz).resolve_left hfactor
    rw [DirichletCharacter.LFunction_modOne_eq, riemannZeta_def_of_ne_zero hs0,
      hZ, zero_div]
  · have hχ := primitive_nonprincipal_of_level_ne_one χ hp hq
    simp only [completion, if_neg hχ] at hz
    have hpow : (q : ℂ) ^ (s / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (.inl (NeZero.ne (q : ℂ)))
    have hZ := (mul_eq_zero.mp hz).resolve_left hpow
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (.inl hs0),
      hZ, zero_div]

/-- The whole characterwise chain has no separately supplied Gaussian,
mass, pole, gamma, or reflection provider. The sole nonstandard premise
is the literal sharp reconstruction for primitive Dirichlet characters.
This is a source candidate, not an unconditional or compiled GRH proof. -/
theorem AHVRPNT_TO_PRIMITIVE_DIRICHLET_GRH_LITERAL
    (h : AHVRPNT_UNCONDITIONAL) : PoissonLelong.PrimitiveDirichletGRH := by
  intro q _ χ hp ρ h0 h1 hz
  have hr : ∀ (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → (1 / 2 : ℝ) < s.re →
        DirichletCharacter.LFunction ψ s ≠ 0 := by
    intro ψ hψ s hs0 hs1 hsR hzero
    have hsne : s ≠ 1 := by rintro rfl; norm_num at hs1
    exact LITERAL_AHVRPNT_RIGHT_ZERO_EXCLUSION ψ hψ (h q ψ hψ) s hsR
      (L_zero_to_regularized_zero ψ s hsne hzero)
  rcases lt_trichotomy ρ.re (1 / 2 : ℝ) with hl | he | hh
  · have hc := completion_eq_zero_of_LFunction_eq_zero hp h0 h1 hz
    have href := completion_reflected_zero χ hp ρ hc
    have hInv : (χ⁻¹).IsPrimitive := by
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
      exact (DirichletCharacter.isPrimitive_def χ).mp hp
    have hre : (1 - ρ).re = 1 - ρ.re := by simp
    have hdual0 : 0 < (1 - ρ).re := by rw [hre]; linarith
    have hdual1 : (1 - ρ).re < 1 := by rw [hre]; linarith
    have hdualR : (1 / 2 : ℝ) < (1 - ρ).re := by rw [hre]; linarith
    have hdual := L_zero_of_completion_zero_in_strip χ⁻¹ hInv
      (1 - ρ) hdual0 hdual1 href
    exact (hr χ⁻¹ hInv (1 - ρ) hdual0 hdual1 hdualR hdual).elim
  · exact he
  · exact (hr χ hp ρ h0 h1 hh hz).elim

end MasterPackage.UniversalHVRLiteralDirichletClosure

#print axioms MasterPackage.UniversalHVRLiteralDirichletClosure.principalCorrection_analyticAt
#print axioms MasterPackage.UniversalHVRLiteralDirichletClosure.LITERAL_CORRECTED_EULER_IDENTITY
#print axioms MasterPackage.UniversalHVRLiteralDirichletClosure.LITERAL_AHVRPNT_RIGHT_ZERO_EXCLUSION
#print axioms MasterPackage.UniversalHVRLiteralDirichletClosure.AHVRPNT_TO_PRIMITIVE_DIRICHLET_GRH_LITERAL
