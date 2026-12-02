import Mathlib

/-!
# C_INF_SMALL_TIME_ENERGY

STATUS = A_TIER_CANDIDATE.
LOCAL_LEAN_EXECUTIONS = 0.
Scalar finite-interval consequences of an explicitly supplied differential
energy law. Nonincrease is proved by first exit, not assumed.
-/

set_option autoImplicit false
set_option Elab.async true

open Set MeasureTheory

noncomputable section
namespace CInfSmallTimeEnergy

/-- The coercivity retained at the actual initial critical norm. -/
def gap (ν c E0 : ℝ) : ℝ := ν - c * E0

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

/-- FTC applied to an absorbed differential energy inequality. -/
theorem integrated_dissipation
    {E D L : ℝ → ℝ} {a t : ℝ} (ht : 0 ≤ t)
    (hE : ContinuousOn E (Icc 0 t))
    (hD : ContinuousOn D (Icc 0 t))
    (hL : ContinuousOn L (Icc 0 t))
    (hderiv : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun r => E r ^ 2) (2 * L s) s)
    (habs : ∀ s ∈ Icc 0 t, L s + a * D s ^ 2 ≤ 0) :
    E t ^ 2 + 2 * a * (∫ s in (0 : ℝ)..t, D s ^ 2) ≤ E 0 ^ 2 := by
  have hLi : IntervalIntegrable L volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht hL
  have hDi : IntervalIntegrable (fun s => D s ^ 2) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht (hD.pow 2)
  have hsum := hLi.add (hDi.const_mul a)
  have hmono := intervalIntegral.integral_mono_on ht hsum
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 t)
    habs
  rw [intervalIntegral.integral_add hLi (hDi.const_mul a),
    intervalIntegral.integral_const_mul] at hmono
  simp only [intervalIntegral.integral_zero] at hmono
  have hFTC : (∫ s in (0 : ℝ)..t, 2 * L s) = E t ^ 2 - E 0 ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun r : ℝ => E r ^ 2) (f' := fun s : ℝ => 2 * L s)
      ht (hE.pow 2) hderiv (hLi.const_mul 2)
  rw [intervalIntegral.integral_const_mul] at hFTC
  nlinarith only [hmono, hFTC]

/-- Bootstrap absorption in the larger radius nu/(4c). -/
theorem bootstrap_absorption
    {ν c e d l : ℝ} (hc : 0 < c)
    (he : e ≤ ν / (4 * c))
    (henergy : l + ν * d ^ 2 ≤ c * e * d ^ 2) :
    l + (3 * ν / 4) * d ^ 2 ≤ 0 := by
  have hden : 0 < 4 * c := by positivity
  have he' := (le_div_iff₀ hden).mp he
  have hce : c * e ≤ ν / 4 := by nlinarith
  have hscaled := mul_le_mul_of_nonneg_right hce (sq_nonneg d)
  nlinarith

/-- The local differential inequality enforces E(t)<=E(0). -/
theorem critical_nonincrease
    {E D L : ℝ → ℝ} {ν c T : ℝ}
    (hν : 0 < ν) (hc : 0 < c)
    (hE : ContinuousOn E (Icc 0 T))
    (hD : ContinuousOn D (Icc 0 T))
    (hL : ContinuousOn L (Icc 0 T))
    (hEnonneg : ∀ s ∈ Icc 0 T, 0 ≤ E s)
    (hderiv : ∀ s ∈ Ioo 0 T,
      HasDerivAt (fun r => E r ^ 2) (2 * L s) s)
    (henergy : ∀ s ∈ Icc 0 T,
      L s + ν * D s ^ 2 ≤ c * E s * D s ^ 2)
    (hinitial : E 0 < ν / (8 * c)) :
    ∀ t ∈ Icc 0 T, E t ≤ E 0 := by
  have hden8 : 0 < 8 * c := by positivity
  have hden4 : 0 < 4 * c := by positivity
  have hsmall8 := (lt_div_iff₀ hden8).mp hinitial
  have hR : E 0 < ν / (4 * c) := by
    apply (lt_div_iff₀ hden4).mpr
    nlinarith
  apply first_exit_invariant hE hR
  intro t ht hsmall
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T :=
    fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hbound := integrated_dissipation ht.1
    (hE.mono hsub) (hD.mono hsub) (hL.mono hsub)
    (fun s hs => hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩)
    (fun s hs => bootstrap_absorption hc (hsmall s hs) (henergy s (hsub hs)))
  have hI : 0 ≤ ∫ s in (0 : ℝ)..t, D s ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 (fun s _ => sq_nonneg (D s))
  have htE := hEnonneg t ht
  have h0E := hEnonneg 0 ⟨le_rfl, ht.1.trans ht.2⟩
  have ha : 0 ≤ 2 * (3 * ν / 4) := by positivity
  have hp := mul_nonneg ha hI
  nlinarith

theorem gap_strict
    {ν c E0 : ℝ} (hc : 0 < c) (hsmall : E0 < ν / (8 * c)) :
    7 * ν / 8 < gap ν c E0 := by
  have hden : 0 < 8 * c := by positivity
  have h := (lt_div_iff₀ hden).mp hsmall
  unfold gap
  nlinarith

/-- Invariance upgrades the bootstrap coefficient to nu-cE(0). -/
theorem gap_absorption
    {ν c E0 e d l : ℝ} (hc : 0 ≤ c) (he : e ≤ E0)
    (henergy : l + ν * d ^ 2 ≤ c * e * d ^ 2) :
    l + gap ν c E0 * d ^ 2 ≤ 0 := by
  have hce := mul_le_mul_of_nonneg_left he hc
  have hscaled := mul_le_mul_of_nonneg_right hce (sq_nonneg d)
  unfold gap
  nlinarith

/-- The derivative of E^4 uses only the supplied derivative of E^2. -/
theorem hasDerivAt_fourth_of_square
    {E : ℝ → ℝ} {L s : ℝ}
    (h : HasDerivAt (fun r => E r ^ 2) (2 * L) s) :
    HasDerivAt (fun r => E r ^ 4) (4 * (E s ^ 2 * L)) s := by
  have hmul :
      HasDerivAt (fun r : ℝ => E r ^ 2 * E r ^ 2)
        ((2 * L) * E s ^ 2 + E s ^ 2 * (2 * L)) s := h.mul h
  have hfun : (fun r : ℝ => E r ^ 2 * E r ^ 2) =
      (fun r : ℝ => E r ^ 4) := by
    funext r
    ring
  have hvalue : (2 * L) * E s ^ 2 + E s ^ 2 * (2 * L) =
      4 * (E s ^ 2 * L) := by
    ring
  rw [hfun, hvalue] at hmul
  exact hmul

/-- Quartic FTC gives the time integral of E^2 D^2 directly. -/
theorem integrated_quartic
    {E D L : ℝ → ℝ} {a t : ℝ} (ht : 0 ≤ t)
    (hE : ContinuousOn E (Icc 0 t))
    (hD : ContinuousOn D (Icc 0 t))
    (hL : ContinuousOn L (Icc 0 t))
    (hderiv : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun r => E r ^ 2) (2 * L s) s)
    (habs : ∀ s ∈ Icc 0 t, L s + a * D s ^ 2 ≤ 0) :
    E t ^ 4 + 4 * a * (∫ s in (0 : ℝ)..t, E s ^ 2 * D s ^ 2)
      ≤ E 0 ^ 4 := by
  have hEL : ContinuousOn (fun s => E s ^ 2 * L s) (Icc 0 t) :=
    (hE.pow 2).mul hL
  have hED : ContinuousOn (fun s => E s ^ 2 * D s ^ 2) (Icc 0 t) :=
    (hE.pow 2).mul (hD.pow 2)
  have hELi : IntervalIntegrable (fun s => E s ^ 2 * L s) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht hEL
  have hEDi : IntervalIntegrable (fun s => E s ^ 2 * D s ^ 2) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht hED
  have hsum := hELi.add (hEDi.const_mul a)
  have hweighted : ∀ s ∈ Icc 0 t,
      E s ^ 2 * L s + a * (E s ^ 2 * D s ^ 2) ≤ 0 := by
    intro s hs
    have h := mul_le_mul_of_nonneg_left (habs s hs) (sq_nonneg (E s))
    nlinarith
  have hmono := intervalIntegral.integral_mono_on ht hsum
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 t)
    hweighted
  rw [intervalIntegral.integral_add hELi (hEDi.const_mul a),
    intervalIntegral.integral_const_mul] at hmono
  simp only [intervalIntegral.integral_zero] at hmono
  have h4 : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun r => E r ^ 4) (4 * (E s ^ 2 * L s)) s :=
    fun s hs => hasDerivAt_fourth_of_square (hderiv s hs)
  have hFTC : (∫ s in (0 : ℝ)..t, 4 * (E s ^ 2 * L s)) =
      E t ^ 4 - E 0 ^ 4 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun r : ℝ => E r ^ 4) (f' := fun s : ℝ => 4 * (E s ^ 2 * L s))
      ht (hE.pow 4) h4 (hELi.const_mul 4)
  rw [intervalIntegral.integral_const_mul] at hFTC
  nlinarith only [hmono, hFTC]

/-- Complete finite-interval energy edge. The invariant bound is derived. -/
theorem critical_energy_quartic
    {E D L : ℝ → ℝ} {ν c T : ℝ}
    (hν : 0 < ν) (hc : 0 < c)
    (hE : ContinuousOn E (Icc 0 T))
    (hD : ContinuousOn D (Icc 0 T))
    (hL : ContinuousOn L (Icc 0 T))
    (hEnonneg : ∀ s ∈ Icc 0 T, 0 ≤ E s)
    (hderiv : ∀ s ∈ Ioo 0 T,
      HasDerivAt (fun r => E r ^ 2) (2 * L s) s)
    (henergy : ∀ s ∈ Icc 0 T,
      L s + ν * D s ^ 2 ≤ c * E s * D s ^ 2)
    (hinitial : E 0 < ν / (8 * c)) :
    7 * ν / 8 < gap ν c (E 0) ∧
      ∀ t ∈ Icc 0 T,
        E t ≤ E 0 ∧
        E t ^ 2 + 2 * gap ν c (E 0) * (∫ s in (0 : ℝ)..t, D s ^ 2)
          ≤ E 0 ^ 2 ∧
        E t ^ 4 + 4 * gap ν c (E 0) *
          (∫ s in (0 : ℝ)..t, E s ^ 2 * D s ^ 2) ≤ E 0 ^ 4 := by
  have hbound := critical_nonincrease hν hc hE hD hL hEnonneg
    hderiv henergy hinitial
  have habs : ∀ s ∈ Icc 0 T,
      L s + gap ν c (E 0) * D s ^ 2 ≤ 0 :=
    fun s hs => gap_absorption hc.le (hbound s hs) (henergy s hs)
  refine ⟨gap_strict hc hinitial, ?_⟩
  intro t ht
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T :=
    fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hderiv' : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun r => E r ^ 2) (2 * L s) s :=
    fun s hs => hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩
  exact ⟨hbound t ht,
    integrated_dissipation ht.1 (hE.mono hsub) (hD.mono hsub) (hL.mono hsub)
      hderiv' (fun s hs => habs s (hsub hs)),
    integrated_quartic ht.1 (hE.mono hsub) (hD.mono hsub) (hL.mono hsub)
      hderiv' (fun s hs => habs s (hsub hs))⟩

/-- Integrating the actual supplied Serrin density against the quartic budget. -/
theorem serrin_budget_from_quartic
    {E D P : ℝ → ℝ} {μ C6 T : ℝ}
    (hμ : 0 < μ) (hT : 0 ≤ T)
    (hE : ContinuousOn E (Icc 0 T))
    (hD : ContinuousOn D (Icc 0 T))
    (hPi : IntervalIntegrable P volume 0 T)
    (hpoint : ∀ s ∈ Icc 0 T, P s ≤ C6 ^ 4 * E s ^ 2 * D s ^ 2)
    (hquartic : E T ^ 4 + 4 * μ *
      (∫ s in (0 : ℝ)..T, E s ^ 2 * D s ^ 2) ≤ E 0 ^ 4) :
    (∫ s in (0 : ℝ)..T, P s) ≤ C6 ^ 4 * E 0 ^ 4 / (4 * μ) := by
  have hEDi : IntervalIntegrable (fun s => E s ^ 2 * D s ^ 2) volume 0 T :=
    ContinuousOn.intervalIntegrable_of_Icc hT ((hE.pow 2).mul (hD.pow 2))
  have hpoint' : ∀ s ∈ Icc 0 T,
      P s ≤ C6 ^ 4 * (E s ^ 2 * D s ^ 2) := by
    intro s hs
    simpa only [mul_assoc] using hpoint s hs
  have hJ := intervalIntegral.integral_mono_on hT hPi
    (hEDi.const_mul (C6 ^ 4)) hpoint'
  rw [intervalIntegral.integral_const_mul] at hJ
  have hbudget : 4 * μ * (∫ s in (0 : ℝ)..T, E s ^ 2 * D s ^ 2) ≤ E 0 ^ 4 := by
    nlinarith [sq_nonneg (E T ^ 2)]
  have hscaled := mul_le_mul_of_nonneg_left hbudget
    (show 0 ≤ C6 ^ 4 by positivity)
  have hden : 0 < 4 * μ := by positivity
  have hscaledJ := mul_le_mul_of_nonneg_left hJ hden.le
  apply (le_div_iff₀ hden).mpr
  nlinarith

end CInfSmallTimeEnergy
end

#print axioms CInfSmallTimeEnergy.first_exit_invariant
#print axioms CInfSmallTimeEnergy.integrated_dissipation
#print axioms CInfSmallTimeEnergy.bootstrap_absorption
#print axioms CInfSmallTimeEnergy.critical_nonincrease
#print axioms CInfSmallTimeEnergy.gap_strict
#print axioms CInfSmallTimeEnergy.gap_absorption
#print axioms CInfSmallTimeEnergy.hasDerivAt_fourth_of_square
#print axioms CInfSmallTimeEnergy.integrated_quartic
#print axioms CInfSmallTimeEnergy.critical_energy_quartic
#print axioms CInfSmallTimeEnergy.serrin_budget_from_quartic

