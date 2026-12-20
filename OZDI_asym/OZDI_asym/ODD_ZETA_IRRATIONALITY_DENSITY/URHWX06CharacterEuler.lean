import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Sample
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# WX-06. The Euler identity for a character germ

The coefficient match is needed only from two onwards. The L-series
ignores index zero, and the von Mangoldt function vanishes at one.
The identification of the standard L-function is local at three.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton
open scoped Topology

def LocalLogLaw (S : AutomorphicData) (d : S.Datum) : Prop :=
  ∀ᶠ w : ℂ in 𝓝 0, DifferentiableAt ℂ (S.standardL d) (primeCayley w) ∧
    S.standardL d (primeCayley w) ≠ 0 ∧
    eulerSeries S d w =
      -deriv (S.standardL d) (primeCayley w) / S.standardL d (primeCayley w)

private theorem character_halfplane : ∀ᶠ s : ℂ in 𝓝 (3 : ℂ), 1 < s.re := by
  have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ho.mem_nhds (show (1 : ℝ) < (3 : ℂ).re by norm_num)

/-- This version allows every modulus, including zero. -/
theorem localLogLaw_of_character (S : AutomorphicData) (d : S.Datum)
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hcoeff : ∀ n : ℕ, 2 ≤ n →
      S.vonMangoldt d n = LanglandsAssembly.AHVRPNTSharpCutoff.twistCoeff χ n)
    (hgerm : S.standardL d =ᶠ[𝓝 (3 : ℂ)] LSeries (fun n => χ (n : ZMod q))) :
    LocalLogLaw S d := by
  have heuler (w : ℂ) : eulerSeries S d w =
      LSeries (AHVRPNTSharpCutoff.twistCoeff χ) (primeCayley w) := by
    unfold eulerSeries
    apply LSeries_congr
    intro n hn
    by_cases h : 2 ≤ n
    · rw [if_pos h, hcoeff n h]
    · have h1 : n = 1 := by omega
      subst n
      simp [AHVRPNTSharpCutoff.twistCoeff, ArithmeticFunction.vonMangoldt_apply_one]
  have hb : LSeries.abscissaOfAbsConv (fun n => χ (n : ZMod q)) ≤ ((1 : ℝ) : EReal) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro x hx
    exact χ.LSeriesSummable_of_one_lt_re (s := (x : ℂ))
      (by simpa only [Complex.ofReal_re] using hx)
  have hc : Tendsto primeCayley (𝓝 (0 : ℂ)) (𝓝 (3 : ℂ)) := by
    have ht : Tendsto primeCayley (𝓝 (0 : ℂ)) (𝓝 (primeCayley 0)) :=
      (analytic_cayley_disk 0 (by simp)).continuousAt
    rwa [show primeCayley 0 = 3 by simp [primeCayley]] at ht
  unfold LocalLogLaw
  filter_upwards [hc.eventually character_halfplane,
    hc.eventually hgerm.eventuallyEq_nhds] with w hw hg
  have hd : DifferentiableAt ℂ (LSeries (fun n => χ (n : ZMod q))) (primeCayley w) :=
    (LSeries_analyticOnNhd (fun n => χ (n : ZMod q)) (primeCayley w)
      (hb.trans_lt (EReal.coe_lt_coe_iff.mpr hw))).differentiableAt
  refine ⟨(hd.hasDerivAt.congr_of_eventuallyEq hg).differentiableAt, ?_, ?_⟩
  · rw [hg.eq_of_nhds]
    exact χ.LSeries_ne_zero_of_one_lt_re hw
  · rw [hg.deriv_eq, hg.eq_of_nhds, heuler w]
    exact χ.LSeries_twist_vonMangoldt_eq hw

/-- A germ of the continued Dirichlet L-function supplies the same local law. -/
theorem localLogLaw_of_LFunction (S : AutomorphicData) (d : S.Datum)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hcoeff : ∀ n : ℕ, 2 ≤ n →
      S.vonMangoldt d n = LanglandsAssembly.AHVRPNTSharpCutoff.twistCoeff χ n)
    (hgerm : S.standardL d =ᶠ[𝓝 (3 : ℂ)] χ.LFunction) :
    LocalLogLaw S d := by
  apply localLogLaw_of_character S d χ hcoeff
  refine hgerm.trans ?_
  filter_upwards [character_halfplane] with s hs
  exact χ.LFunction_eq_LSeries hs

#print axioms localLogLaw_of_character
#print axioms localLogLaw_of_LFunction

end Secondgen.Admission.OddURH.WX06

end
