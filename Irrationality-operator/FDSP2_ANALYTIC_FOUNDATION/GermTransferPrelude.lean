import FDSP2_ANALYTIC_FOUNDATION.Core
import Mathlib.Analysis.Analytic.IsolatedZeros

open Filter Set Topology

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.AnalyticFoundation

open NumberTheory.FrontdoorSpecialisation2.Hyper

/-- An eventual statement in the FDSP₂ right-half-plane filter is exactly
a statement holding on some complete right half-plane. -/
theorem rightHalf_eventually_iff {p : ℂ → Prop} :
    (∀ᶠ z in rightHalf, p z) ↔
      ∃ R : ℝ, ∀ z : ℂ, R ≤ z.re → p z := by
  rw [rightHalf, Filter.eventually_comap, Filter.eventually_atTop]
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R, ?_⟩
    intro z hz
    exact hR z.re hz z rfl
  · rintro ⟨R, hR⟩
    refine ⟨R, ?_⟩
    intro r hr z hz
    exact hR z (hr.trans_eq hz.symm)

/-- The right-half-plane filter eventually lies in every fixed open
right half-plane, including the FDSP₂ common branch domain. -/
theorem branchDomain_eventually_rightHalf (rho : ℝ) :
    ∀ᶠ z in rightHalf, z ∈ branchDomain rho := by
  rw [rightHalf, Filter.eventually_comap, Filter.eventually_atTop]
  refine ⟨2 - rho * Real.log rho, ?_⟩
  intro r hr z hz
  change 1 < z.re + rho * Real.log rho
  rw [hz]
  linarith


/-- For a function analytic on the common branch domain, vanishing as a
right-half-plane germ is equivalent to vanishing as a codiscrete meromorphic
germ on the domain. The proof uses the open right tail and the analytic
identity theorem in both directions. -/
theorem analytic_zero_rightHalf_iff_codiscrete
    {U : Set ℂ} (hU : IsConnected U) (hOpen : IsOpen U)
    (hTail : ∀ᶠ z in rightHalf, z ∈ U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    f =ᶠ[rightHalf] (0 : ℂ → ℂ) ↔
      f =ᶠ[codiscreteWithin U] (0 : ℂ → ℂ) := by
  constructor
  · intro hright
    obtain ⟨R, hR⟩ := rightHalf_eventually_iff.mp hright
    obtain ⟨RU, hRU⟩ := rightHalf_eventually_iff.mp hTail
    let z₀ : ℂ := (max R RU + 1 : ℝ)
    have hz₀ : max R RU < z₀.re := by
      change max R RU < max R RU + 1
      exact lt_add_of_pos_right _ zero_lt_one
    have hz₀U : z₀ ∈ U := hRU z₀ ((le_max_right R RU).trans hz₀.le)
    have hlocal : f =ᶠ[𝓝 z₀] (0 : ℂ → ℂ) := by
      have hopen : {z : ℂ | R < z.re} ∈ 𝓝 z₀ := by
        apply (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        exact (le_max_left R RU).trans_lt hz₀
      filter_upwards [hopen] with z hz
      exact hR z (le_of_lt hz)
    have hEq : EqOn f 0 U :=
      hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hU.isPreconnected hz₀U hlocal
    filter_upwards [Filter.self_mem_codiscreteWithin U] with z hz
    exact hEq hz
  · intro hcod
    have hset : {z : ℂ | f z = 0} ∈ codiscreteWithin U := hcod
    obtain ⟨x, hx⟩ := hU.nonempty
    have hpunct :=
      (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hset) x hx
    have hpunct0 : ∀ᶠ z in 𝓝[≠] x, f z = 0 := by
      filter_upwards [hpunct, mem_nhdsWithin_of_mem_nhds (hOpen.mem_nhds hx)] with z hz hzU
      rcases hz with hz | hz
      · exact hz
      · exact (hz hzU).elim
    have hEq : EqOn f 0 U :=
      hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
        hU.isPreconnected hx hpunct0.frequently
    filter_upwards [hTail] with z hz
    exact hEq hz

end NumberTheory.FrontdoorSpecialisation2.AnalyticFoundation

end
