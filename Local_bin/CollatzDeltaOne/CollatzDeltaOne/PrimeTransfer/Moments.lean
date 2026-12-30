import Mathlib

/-!
# Local moments at the Collatz density boundary

This module proves the implication from the analytic estimates of §4
to (6), including divergence at equality. The inputs separate the
real-axis asymptotic (4), the tent comparison (5), and the estimates on
the coefficient shells. No distribution theorem for primes or Collatz
starts is assumed implicitly. The proof works with any complex function
satisfying the indicated estimates at a fixed window T.
-/

noncomputable section

namespace CollatzDeltaOne.PrimeTransfer.Moments

open Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false

/-- Modulus on the real axis at 1 + u. For the products of §4 this
is the positive real value of the product. -/
def radial (G : ℂ → ℂ) (u : ℝ) : ℝ := ‖G (1 + (u : ℂ))‖

/-- The integral before the supremum in the definition of I_r(T;G). -/
def localMoment (G : ℂ → ℂ) (T r h : ℝ) : ℝ :=
  ∫ t in -T..T, ‖G (1 + (h : ℂ) + (t : ℂ) * Complex.I)‖ ^ r

/-- Uniform boundedness avoids a convention for an infinite real supremum. -/
def FiniteMoment (G : ℂ → ℂ) (T r : ℝ) : Prop :=
  ∃ K : ℝ, ∀ h ∈ Ioc (0 : ℝ) 1, localMoment G T r h ≤ K

/-- (4), written with a specified correction L and leading constant C. -/
def NormalizedLimit (G : ℂ → ℂ) (b : ℝ) (L : ℝ → ℝ) (C : ℝ) : Prop :=
  Tendsto (fun u : ℝ => u ^ b * radial G u / Real.exp (L (1/u)))
    (𝓝[>] (0 : ℝ)) (𝓝 C)

/-- The correction from the late successes is nonnegative. It may be unbounded. -/
def RadialAsymptotic (G : ℂ → ℂ) (b : ℝ) : Prop :=
  ∃ (L : ℝ → ℝ) (C : ℝ), (∀ y > 0, 0 ≤ L y) ∧ 0 < C ∧ NormalizedLimit G b L C

/-- The comparison (5). The factor c is independent of h. -/
def TentComparison (G : ℂ → ℂ) (T r : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ h ∈ Ioc (0 : ℝ) 1,
    c * (∫ u in h..h+1, radial G u ^ r) ≤ localMoment G T r h

/-- Gaussian majorization and the squared coefficient estimate
B_j² ≪ (j+1)^(rb-2+ε) from the end of §4. The estimates are uniform in h.
The bound is requested for every positive ε regardless of the order r. -/
def ShellControl (G : ℂ → ℂ) (b T r : ℝ) : Prop :=
  ∃ (B : ℝ → ℕ → ℝ) (A : ℝ), 0 ≤ A ∧
    (∀ h ∈ Ioc (0 : ℝ) 1, localMoment G T r h ≤ A * ∑' j : ℕ, (B h j)^2) ∧
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 ≤ D ∧
      ∀ h ∈ Ioc (0 : ℝ) 1, ∀ j : ℕ,
        (B h j)^2 ≤ D * (1 / (((j+1 : ℕ) : ℝ) ^ (2 - r*b - ε)))

variable {G : ℂ → ℂ} {b T r : ℝ}

/-- The one-sided consequence of (4) needed at the critical exponent. -/
theorem radial_lower (hG : RadialAsymptotic G b) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ u ∈ Ioc (0 : ℝ) δ, c ≤ u ^ b * radial G u := by
  obtain ⟨L, C, hL, hC, hlim⟩ := hG
  unfold NormalizedLimit at hlim
  have he : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      C/2 < u ^ b * radial G u / Real.exp (L (1/u)) :=
    hlim.eventually (lt_mem_nhds (show C/2 < C by linarith))
  obtain ⟨d, hd, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  have hd' : 0 < d := hd
  refine ⟨C/2, min d 1, by positivity, lt_min hd' zero_lt_one, min_le_right _ _, ?_⟩
  intro u hu
  have hu0 : 0 < u := hu.1
  have h : C/2 < u ^ b * radial G u / Real.exp (L (1/u)) :=
    hsub (show u ∈ Ioc (0 : ℝ) d from ⟨hu0, hu.2.trans (min_le_left _ _)⟩)
  have he1 : 1 ≤ Real.exp (L (1/u)) := Real.one_le_exp_iff.mpr (hL _ (by positivity))
  exact (le_mul_of_one_le_right (by positivity : 0 ≤ C/2) he1).trans
    ((lt_div_iff₀ (Real.exp_pos _)).mp h).le

/-- For rb ≥ 1 the radial integrand dominates a multiple of 1/u. -/
theorem critical_integrand {u c : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hc : 0 < c)
    (hl : c ≤ u ^ b * radial G u) (hr : 0 < r) (hbr : 1 ≤ r*b) :
    c ^ r * u⁻¹ ≤ radial G u ^ r := by
  have hg : 0 ≤ radial G u := norm_nonneg _
  have hp := Real.rpow_le_rpow hc.le hl hr.le
  rw [Real.mul_rpow (Real.rpow_nonneg hu.le b) hg, ← Real.rpow_mul hu.le] at hp
  have hpow : u ^ (b*r) ≤ u := by
    have hh : (1:ℝ) ≤ b*r := by rwa [mul_comm b r]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hu hu' hh
  rw [← div_eq_mul_inv, div_le_iff₀ hu, mul_comm (radial G u ^ r)]
  exact hp.trans (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hg r))

/-- The integral comparison uses the whole interval [h,δ] even when rb = 1. -/
theorem logarithmic_lower (hG : RadialAsymptotic G b)
    (hcont : ContinuousOn (radial G) (Ioi 0)) (htent : TentComparison G T r)
    (hr : 0 < r) (hbr : 1 ≤ r*b) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ h ∈ Ioc (0 : ℝ) δ,
        A * (Real.log δ - Real.log h) ≤ localMoment G T r h := by
  obtain ⟨c, δ, hc, hδ, hδ1, hl⟩ := radial_lower hG
  obtain ⟨K, hK, hcomp⟩ := htent
  refine ⟨K * c ^ r, δ, mul_pos hK (Real.rpow_pos_of_pos hc _), hδ, hδ1, ?_⟩
  intro h hh
  have h0 : 0 < h := hh.1
  have hle : h ≤ δ := hh.2
  have hh1 : δ ≤ h+1 := by linarith
  have hpow : ContinuousOn (fun u => radial G u ^ r) (Ioi 0) :=
    hcont.rpow_const (fun _ _ => Or.inr hr.le)
  have hint (z : ℝ) (hz : h ≤ z) :
      IntervalIntegrable (fun u => radial G u ^ r) volume h z :=
    ContinuousOn.intervalIntegrable_of_Icc hz
      (hpow.mono ((Icc_subset_Ioi_iff hz).mpr h0))
  have hi : IntervalIntegrable (fun u : ℝ => u⁻¹) volume h δ :=
    intervalIntegrable_inv_iff.mpr (Or.inr (notMem_uIcc_of_lt h0 hδ))
  have hsmall : (∫ u in h..δ, c ^ r * u⁻¹) ≤ ∫ u in h..δ, radial G u ^ r := by
    refine intervalIntegral.integral_mono_on hle (hi.const_mul _) (hint δ hle) ?_
    intro u hu
    have hu0 := lt_of_lt_of_le h0 hu.1
    exact critical_integrand hu0 (hu.2.trans hδ1) hc (hl u ⟨hu0, hu.2⟩) hr hbr
  have hlarge : (∫ u in h..δ, radial G u ^ r) ≤ ∫ u in h..h+1, radial G u ^ r := by
    refine intervalIntegral.integral_mono_interval le_rfl hle hh1 ?_ (hint _ (by linarith))
    exact Eventually.of_forall (fun u =>
      Real.rpow_nonneg (show 0 ≤ radial G u from norm_nonneg _) r)
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h0 hδ,
    Real.log_div hδ.ne' h0.ne'] at hsmall
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hsmall.trans hlarge) hK.le).trans
    (hcomp h ⟨h0, hle.trans hδ1⟩)

/-- The full local integral tends to infinity, including at the boundary. -/
theorem moment_tendsto_atTop (hG : RadialAsymptotic G b)
    (hcont : ContinuousOn (radial G) (Ioi 0)) (htent : TentComparison G T r)
    (hr : 0 < r) (hbr : 1 ≤ r*b) :
    Tendsto (localMoment G T r) (𝓝[>] (0 : ℝ)) atTop := by
  obtain ⟨A, δ, hA, hδ, _, hlow⟩ := logarithmic_lower hG hcont htent hr hbr
  have hlog : Tendsto (fun h => Real.log δ - Real.log h) (𝓝[>] (0 : ℝ)) atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_left _ _ (tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero)
  refine tendsto_atTop_mono' _ ?_ (hlog.const_mul_atTop hA)
  filter_upwards [Ioc_mem_nhdsGT hδ] with h hh
  exact hlow h hh

theorem critical_divergence (hb : 0 < b) (hG : RadialAsymptotic G b)
    (hcont : ContinuousOn (radial G) (Ioi 0)) (htent : TentComparison G T (1/b)) :
    Tendsto (localMoment G T (1/b)) (𝓝[>] (0 : ℝ)) atTop :=
  moment_tendsto_atTop hG hcont htent (by positivity)
    (by rw [one_div, inv_mul_cancel₀ hb.ne'])

/-- Below the threshold the power in the majorizing series exceeds one. -/
theorem finite_of_subcritical (hshell : ShellControl G b T r)
    (hbr : r*b < 1) : FiniteMoment G T r := by
  obtain ⟨B, A, hA, hgauss, hB⟩ := hshell
  let ε := (1-r*b)/2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨D, _, hD⟩ := hB ε he
  let p := 2-r*b-ε
  have hp : 1 < p := by unfold p ε; linarith
  let f : ℕ → ℝ := fun j => D * (1 / (((j+1 : ℕ) : ℝ) ^ p))
  have hsum : Summable f := by
    have hs : Summable (fun j : ℕ => 1 / ((j : ℝ) ^ p)) :=
      Real.summable_one_div_nat_rpow.mpr hp
    exact ((summable_nat_add_iff 1).mpr hs).mul_left D
  refine ⟨A * ∑' j, f j, ?_⟩
  intro h hh
  have hmajor : ∀ j, (B h j)^2 ≤ f j := hD h hh
  have hlocal : Summable (fun j => (B h j)^2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hmajor hsum
  exact (hgauss h hh).trans (mul_le_mul_of_nonneg_left (hlocal.tsum_le_tsum hmajor hsum) hA)

/-- Equation (6), with every analytic input exposed. -/
theorem finiteMoment_iff (hG : RadialAsymptotic G b)
    (hcont : ContinuousOn (radial G) (Ioi 0)) (htent : TentComparison G T r)
    (hshell : ShellControl G b T r) (hr : 0 < r) :
    FiniteMoment G T r ↔ r*b < 1 := by
  refine ⟨?_, finite_of_subcritical hshell⟩
  rintro ⟨K, hK⟩
  by_contra hn
  have hd := moment_tendsto_atTop hG hcont htent hr (le_of_not_gt hn)
  have hu : ∀ᶠ h in 𝓝[>] (0 : ℝ), K < localMoment G T r h :=
    hd.eventually (eventually_gt_atTop K)
  obtain ⟨h, hgt, hh⟩ := (hu.and (show ∀ᶠ h in 𝓝[>] (0 : ℝ),
      h ∈ Ioc (0 : ℝ) 1 from Ioc_mem_nhdsGT zero_lt_one)).exists
  exact hgt.not_ge (hK h hh)

/-- A finite moment at the reciprocal precision gives a strict deficit bound. -/
theorem deficit_lt_of_finite (hG : RadialAsymptotic G b)
    (hcont : ContinuousOn (radial G) (Ioi 0)) {ε : ℝ} (he : 0 < ε)
    (htent : TentComparison G T (1/ε)) (hshell : ShellControl G b T (1/ε))
    (hfin : FiniteMoment G T (1/ε)) : b < ε := by
  have h := (finiteMoment_iff hG hcont htent hshell (by positivity)).mp hfin
  rwa [div_mul_eq_mul_div, one_mul, div_lt_one he] at h

/-- An unbounded family of finite orders is equivalent to zero deficit. -/
theorem unbounded_orders_iff (hb : 0 ≤ b) (hG : RadialAsymptotic G b)
    (hcont : ContinuousOn (radial G) (Ioi 0))
    (htent : ∀ r : ℝ, 0 < r → TentComparison G T r)
    (hshell : ∀ r : ℝ, 0 < r → ShellControl G b T r) :
    (∀ M : ℝ, ∃ r : ℝ, M < r ∧ 0 < r ∧ FiniteMoment G T r) ↔ b = 0 := by
  constructor
  · intro h
    by_contra hn
    have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hn)
    obtain ⟨r, hrb, hr, hf⟩ := h (1/b)
    have hlt := (finiteMoment_iff hG hcont (htent r hr) (hshell r hr) hr).mp hf
    exact ((div_lt_iff₀ hb').mp hrb).not_ge hlt.le
  · intro h M
    obtain ⟨r, hr⟩ := exists_gt (max M 0)
    have hp : 0 < r := (le_max_right M 0).trans_lt hr
    refine ⟨r, (le_max_left _ _).trans_lt hr, hp, finite_of_subcritical (hshell r hp) ?_⟩
    rw [h, mul_zero]
    exact zero_lt_one

#print axioms critical_divergence
#print axioms finiteMoment_iff
#print axioms unbounded_orders_iff

end CollatzDeltaOne.PrimeTransfer.Moments
end
