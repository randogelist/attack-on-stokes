import H12_CRITICAL_ABSORPTION
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
Scalar time calculus for C_INF_SIGMA_ZERO_SMALL.

Status: A_TIER_CANDIDATE. No local Lean execution.
The functions in this module are real scalar profiles. Identification with
actual NSE norms and the differentiated PDE identity is a separate endpoint.
The first-exit argument is proved here; invariant smallness is not an input.
-/

set_option autoImplicit false
set_option Elab.async true

open Set MeasureTheory

namespace CInfSmall.TimeCalculus

noncomputable section

/-- A compact first-exit argument. The prefix premise is needed only on an
interval which remains inside the larger bootstrap region. -/
theorem first_exit_invariant
    {E : ℝ → ℝ} {T R : ℝ}
    (hE : ContinuousOn E (Icc 0 T))
    (hinitial : E 0 < R)
    (hprefix : ∀ t ∈ Icc 0 T,
      (∀ s ∈ Icc 0 t, E s ≤ R) → E t ≤ E 0) :
    ∀ t ∈ Icc 0 T, E t ≤ E 0 := by
  have hregion : ∀ t ∈ Icc 0 T, E t ≤ R := by
    intro t ht
    by_contra hnot
    have hRt : R < E t := lt_of_not_ge hnot
    have hEt : ContinuousOn E (Icc 0 t) :=
      hE.mono (fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩)
    let S : Set ℝ := Icc 0 t ∩ E ⁻¹' {R}
    have hSne : S.Nonempty := by
      obtain ⟨s, hs, heq⟩ :=
        intermediate_value_Icc ht.1 hEt ⟨hinitial.le, hRt.le⟩
      exact ⟨s, hs, heq⟩
    have hSclosed : IsClosed S := by
      exact hEt.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hScompact : IsCompact S :=
      isCompact_Icc.of_isClosed_subset hSclosed (fun _ hs => hs.1)
    obtain ⟨c, hc⟩ := hScompact.exists_isLeast hSne
    have hc0 : 0 ≤ c := hc.1.1.1
    have hct : c ≤ t := hc.1.1.2
    have hcR : E c = R := hc.1.2
    have hcT : c ∈ Icc 0 T := ⟨hc0, hct.trans ht.2⟩
    have hbefore : ∀ s ∈ Icc 0 c, E s ≤ R := by
      intro s hs
      by_contra hsn
      have hRs : R < E s := lt_of_not_ge hsn
      have hEs : ContinuousOn E (Icc 0 s) :=
        hEt.mono (fun _ hx => ⟨hx.1, hx.2.trans (hs.2.trans hct)⟩)
      obtain ⟨r, hr, hrR⟩ :=
        intermediate_value_Icc hs.1 hEs ⟨hinitial.le, hRs.le⟩
      have hrS : r ∈ S := ⟨⟨hr.1, hr.2.trans (hs.2.trans hct)⟩, hrR⟩
      have hcr : c ≤ r := hc.2 hrS
      have hsc : s = c := le_antisymm hs.2 (hcr.trans hr.2)
      rw [hsc, hcR] at hRs
      exact (lt_irrefl R) hRs
    have hce := hprefix c hcT hbefore
    rw [hcR] at hce
    exact (not_le_of_gt hinitial) hce
  intro t ht
  exact hprefix t ht (fun s hs => hregion s ⟨hs.1, hs.2.trans ht.2⟩)

/-- Actual interval integration of the supplied scalar energy differential
law, while the norm profile lies in the bootstrap region. -/
theorem prefix_integrated_dissipation
    {E D L : ℝ → ℝ} {ν C t : ℝ}
    (hν : 0 < ν) (hC : 0 < C) (ht : 0 ≤ t)
    (hE : ContinuousOn E (Icc 0 t))
    (hD : ContinuousOn D (Icc 0 t))
    (hL : ContinuousOn L (Icc 0 t))
    (hEnonneg : ∀ s ∈ Icc 0 t, 0 ≤ E s)
    (hDnonneg : ∀ s ∈ Icc 0 t, 0 ≤ D s)
    (hderiv : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun r => E r ^ 2) (2 * L s) s)
    (henergy : ∀ s ∈ Icc 0 t,
      L s + ν * D s ^ 2 ≤ C * E s * D s ^ 2)
    (hsmall : ∀ s ∈ Icc 0 t,
      E s ≤ H12CriticalAbsorption.criticalRadius ν C) :
    E t ^ 2 + (3 * ν / 2) * (∫ s in (0 : ℝ)..t, D s ^ 2)
      ≤ E 0 ^ 2 := by
  have hDsq : ContinuousOn (fun s => D s ^ 2) (Icc 0 t) :=
    (continuous_pow 2 : Continuous (fun x : ℝ => x ^ 2)).comp_continuousOn' hD
  have hEsq : ContinuousOn (fun s => E s ^ 2) (Icc 0 t) :=
    (continuous_pow 2 : Continuous (fun x : ℝ => x ^ 2)).comp_continuousOn' hE
  have hLi : IntervalIntegrable L volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht hL
  have hDi : IntervalIntegrable (fun s => D s ^ 2) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht hDsq
  have hsum : IntervalIntegrable
      (fun s => L s + (3 * ν / 4) * D s ^ 2) volume 0 t :=
    hLi.add (hDi.const_mul (3 * ν / 4))
  have habs : ∀ s ∈ Icc 0 t,
      L s + (3 * ν / 4) * D s ^ 2 ≤ (0 : ℝ) := by
    intro s hs
    exact H12CriticalAbsorption.absorbed_energy_inequality
      hν hC (hEnonneg s hs) (hDnonneg s hs)
      (hsmall s hs) (henergy s hs)
  have hmono := intervalIntegral.integral_mono_on ht hsum
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 t)
    habs
  rw [intervalIntegral.integral_add hLi (hDi.const_mul (3 * ν / 4)),
    intervalIntegral.integral_const_mul] at hmono
  simp only [intervalIntegral.integral_zero] at hmono
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    ht hEsq hderiv (hLi.const_mul 2)
  rw [intervalIntegral.integral_const_mul] at hFTC
  linarith

/-- First exit and FTC combined. All conclusions hold on an arbitrary
finite interval; no global existence assumption occurs. -/
theorem critical_first_exit_integrated
    {E D L : ℝ → ℝ} {ν C T : ℝ}
    (hν : 0 < ν) (hC : 0 < C)
    (hE : ContinuousOn E (Icc 0 T))
    (hD : ContinuousOn D (Icc 0 T))
    (hL : ContinuousOn L (Icc 0 T))
    (hEnonneg : ∀ s ∈ Icc 0 T, 0 ≤ E s)
    (hDnonneg : ∀ s ∈ Icc 0 T, 0 ≤ D s)
    (hderiv : ∀ s ∈ Ioo 0 T,
      HasDerivAt (fun r => E r ^ 2) (2 * L s) s)
    (henergy : ∀ s ∈ Icc 0 T,
      L s + ν * D s ^ 2 ≤ C * E s * D s ^ 2)
    (hinitial : E 0 < H12CriticalAbsorption.initialRadius ν C) :
    ∀ t ∈ Icc 0 T,
      E t ≤ E 0 ∧
      E t ^ 2 + (3 * ν / 2) * (∫ s in (0 : ℝ)..t, D s ^ 2)
        ≤ E 0 ^ 2 := by
  have hR : E 0 < H12CriticalAbsorption.criticalRadius ν C :=
    hinitial.trans (H12CriticalAbsorption.initialRadius_lt_criticalRadius hν hC)
  have hprefix : ∀ t ∈ Icc 0 T,
      (∀ s ∈ Icc 0 t, E s ≤ H12CriticalAbsorption.criticalRadius ν C) →
      E t ^ 2 + (3 * ν / 2) * (∫ s in (0 : ℝ)..t, D s ^ 2)
        ≤ E 0 ^ 2 := by
    intro t ht hsmall
    have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T :=
      fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩
    exact prefix_integrated_dissipation hν hC ht.1
      (hE.mono hsub) (hD.mono hsub) (hL.mono hsub)
      (fun s hs => hEnonneg s (hsub hs))
      (fun s hs => hDnonneg s (hsub hs))
      (fun s hs => hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩)
      (fun s hs => henergy s (hsub hs)) hsmall
  have hnonincrease : ∀ t ∈ Icc 0 T, E t ≤ E 0 := by
    apply first_exit_invariant hE hR
    intro t ht hsmall
    have h := hprefix t ht hsmall
    have hI : 0 ≤ ∫ s in (0 : ℝ)..t, D s ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 (fun s _ => sq_nonneg (D s))
    have htE := hEnonneg t ht
    have h0E := hEnonneg 0 ⟨le_rfl, ht.1.trans ht.2⟩
    have hcoef : 0 ≤ 3 * ν / 2 := by positivity
    have hprod : 0 ≤ (3 * ν / 2) * (∫ s in (0 : ℝ)..t, D s ^ 2) :=
      mul_nonneg hcoef hI
    nlinarith
  intro t ht
  refine ⟨hnonincrease t ht, hprefix t ht ?_⟩
  intro s hs
  exact (hnonincrease s ⟨hs.1, hs.2.trans ht.2⟩).trans hR.le

/-- Scalar normalization of the critical dissipation budget. -/
theorem serrin_budget_of_dissipation
    {ν C6 E0 I J : ℝ}
    (hν : 0 < ν)
    (hI : (3 * ν / 2) * I ≤ E0 ^ 2)
    (hJ : J ≤ (C6 ^ 4 * E0 ^ 2) * I) :
    J ≤ (2 * C6 ^ 4 * E0 ^ 4) / (3 * ν) := by
  have hmulJ := mul_le_mul_of_nonneg_left hJ
    (show 0 ≤ 3 * ν by positivity)
  have hmulI := mul_le_mul_of_nonneg_left hI
    (show 0 ≤ 2 * C6 ^ 4 * E0 ^ 2 by positivity)
  apply (le_div_iff₀ (show 0 < 3 * ν by positivity)).2
  nlinarith

/-- An actual finite time integral of a supplied Serrin density.
In the PDE adapter P(t)=||u(t)||_6^4 and the pointwise premise is supplied
by physical Fourier interpolation and the H^1 -> L^6 embedding. -/
theorem dissipation_to_serrin46
    {E D P : ℝ → ℝ} {ν C6 T : ℝ}
    (hν : 0 < ν) (hT : 0 ≤ T)
    (hEnonneg : ∀ s ∈ Icc 0 T, 0 ≤ E s)
    (hEbound : ∀ s ∈ Icc 0 T, E s ≤ E 0)
    (hDi : IntervalIntegrable (fun s => D s ^ 2) volume 0 T)
    (hPi : IntervalIntegrable P volume 0 T)
    (hpoint : ∀ s ∈ Icc 0 T,
      P s ≤ C6 ^ 4 * E s ^ 2 * D s ^ 2)
    (hdiss : E T ^ 2 + (3 * ν / 2) * (∫ s in (0 : ℝ)..T, D s ^ 2)
      ≤ E 0 ^ 2) :
    (∫ s in (0 : ℝ)..T, P s) ≤
      (2 * C6 ^ 4 * E 0 ^ 4) / (3 * ν) := by
  have h0 : 0 ≤ E 0 := hEnonneg 0 ⟨le_rfl, hT⟩
  have hmono : ∀ s ∈ Icc 0 T,
      P s ≤ (C6 ^ 4 * E 0 ^ 2) * D s ^ 2 := by
    intro s hs
    have hs0 := hEnonneg s hs
    have hsE := hEbound s hs
    have hs2 : E s ^ 2 ≤ E 0 ^ 2 := by nlinarith
    have hscaled := mul_le_mul_of_nonneg_left hs2
      (show 0 ≤ C6 ^ 4 by positivity)
    exact (hpoint s hs).trans
      (mul_le_mul_of_nonneg_right hscaled (sq_nonneg (D s)))
  have hJ := intervalIntegral.integral_mono_on hT hPi
    (hDi.const_mul (C6 ^ 4 * E 0 ^ 2)) hmono
  rw [intervalIntegral.integral_const_mul] at hJ
  apply serrin_budget_of_dissipation hν _ hJ
  nlinarith [sq_nonneg (E T)]

end

end CInfSmall.TimeCalculus
