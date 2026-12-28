import MMSMPhysical.TotalAction.Transport.Spine.Bernstein

/-!
BX38. Spatial estimates on one time slice at one cutoff. The tested
equation, cancellations and product estimates are spatial hypotheses.
In the solenoidal representation B may include the Leray projection
and grad may be zero. No continuity of B on all of L² is required.
-/

noncomputable section
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- low = a, z = b and prev = h in (83). Only the three indicated
first arguments of B(·,v) are tested. The product bounds use sums of
individual Fourier amplitudes and gradients before (84)–(85). -/
structure Interaction (ν q L Htop : ℝ) (u F prev w : H) where
  d : ℕ
  dimension : 3 ≤ d
  viscosity : 0 ≤ ν
  spectrum : Spectrum d q L Htop
  B : H →ₗ[ℝ] H →ₗ[ℝ] H
  v : H
  low : H
  z : H
  lap : H
  grad : H
  D : ℝ
  cut : u = v + w
  lowCut : v = low + z
  previous : prev = z + w
  orthogonal : ⟪z, w⟫ = 0
  equation : F = ν • lap - B u u - grad
  transport : ⟪w, B u w⟫ = 0
  support : ⟪w, B low low⟫ = 0
  pressure : ⟪w, grad⟫ = 0
  diffusion : ⟪w, lap⟫ = -D
  coercive : q ^ 2 * ‖w‖ ^ 2 ≤ D
  bandGrad : ℝ
  bandGrad_nn : 0 ≤ bandGrad
  bandGrad_le : bandGrad ≤ q * ‖z‖
  productV : ∀ x : H, x = w ∨ x = z ∨ x = prev →
    ‖B x v‖ ≤ ‖x‖ * spectrum.gradV
  productLow : ‖B low z‖ ≤ spectrum.lowAmp * bandGrad

variable {ν q L Htop : ℝ} {u F prev w : H}

/-- (83). Keep the adjacent annulus and the strict high part together. -/
theorem Interaction.balance (p : Interaction ν q L Htop u F prev w) :
    (2 * ⟪w, F⟫) / 2 + ν * p.D =
      -(⟪w, p.B prev p.v⟫ + ⟪w, p.B p.low p.z⟫) := by
  have h := projected_balance p.B u p.v p.low p.z w p.lap p.grad F ν p.D
    p.cut p.lowCut p.transport p.support p.pressure p.diffusion p.equation
  have hsum : ⟪w, p.B prev p.v⟫ = ⟪w, p.B p.z p.v⟫ + ⟪w, p.B w p.v⟫ := by
    calc
      _ = ⟪w, p.B (p.z + w) p.v⟫ :=
        congrArg (fun x : H => ⟪w, p.B x p.v⟫) p.previous
      _ = _ := by rw [map_add, LinearMap.add_apply, inner_add_right]
  linarith only [h, hsum]

theorem Interaction.advect (p : Interaction ν q L Htop u F prev w)
    (hq : 0 < q) (x : H) (hx : x = w ∨ x = p.z ∨ x = prev) :
    ‖p.B x p.v‖ ≤ ‖x‖ * (kappa p.d * q * (L / 2 + Htop)) :=
  (p.productV x hx).trans (mul_le_mul_of_nonneg_left (p.spectrum.grad_le hq)
    (norm_nonneg x))

theorem Interaction.lowBand (p : Interaction ν q L Htop u F prev w)
    (hl : 0 ≤ L) : ‖p.B p.low p.z‖ ≤ kappa p.d * L * (q * ‖p.z‖) :=
  p.productLow.trans (mul_le_mul p.spectrum.low_le p.bandGrad_le p.bandGrad_nn
    (mul_nonneg (kappa_nonneg p.d) hl))

/-- The factor 1/3 is retained for the joint estimate below. Here it
suffices to replace it by 1, giving the original estimates (86). -/
def Interaction.split (p : Interaction ν q L Htop u F prev w)
    (hq : 0 < q) (hl : 0 ≤ L) (hh : 0 ≤ Htop) :
    Split ν q (L + Htop) u F prev w := by
  have hk : kappa p.d ≤ 1 := (kappa_le p.dimension).trans (by norm_num)
  have hg : kappa p.d * q * (L / 2 + Htop) ≤ q * (L + Htop) := by
    have hc : kappa p.d * q ≤ q := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hk hq.le
    exact mul_le_mul hc (by linarith only [hl]) (by positivity) hq.le
  have ha : kappa p.d * L ≤ L + Htop := by
    linarith only [mul_le_mul_of_nonneg_right hk hl, hh]
  exact {
    B := p.B
    v := p.v
    low := p.low
    z := p.z
    lap := p.lap
    grad := p.grad
    D := p.D
    cut := p.cut
    lowCut := p.lowCut
    previous := p.previous
    orthogonal := p.orthogonal
    equation := p.equation
    transport := p.transport
    support := p.support
    pressure := p.pressure
    diffusion := p.diffusion
    coercive := p.coercive
    selfNorm := (p.advect hq w (.inl rfl)).trans
      (mul_le_mul_of_nonneg_left hg (norm_nonneg w))
    bandNorm := (p.advect hq p.z (.inr (.inl rfl))).trans
      (mul_le_mul_of_nonneg_left hg (norm_nonneg p.z))
    lowNorm := (p.lowBand hl).trans (mul_le_mul_of_nonneg_right ha (by positivity)) }

/-- All three signed pairings, including the actual dissipation p.D. -/
def Interaction.pairings (p : Interaction ν q L Htop u F prev w)
    (hq : 0 < q) (hl : 0 ≤ L) (hh : 0 ≤ Htop) :
    Pairings ν q (‖w‖ ^ 2) (‖prev‖ ^ 2) (2 * ⟪w, F⟫) (L + Htop) :=
  (p.split hq hl hh).pairings

/-- First line of (87). Only the two grouped terms are estimated. -/
theorem Interaction.joint (p : Interaction ν q L Htop u F prev w)
    (hq : 0 < q) (hl : 0 ≤ L) :
    |⟪w, p.B prev p.v⟫ + ⟪w, p.B p.low p.z⟫| ≤
      kappa p.d * q * ‖w‖ * ((L / 2 + Htop) * ‖prev‖ + L * ‖p.z‖) := by
  have ha := (abs_real_inner_le_norm w (p.B prev p.v)).trans
    (mul_le_mul_of_nonneg_left (p.advect hq prev (.inr (.inr rfl))) (norm_nonneg w))
  have hb := (abs_real_inner_le_norm w (p.B p.low p.z)).trans
    (mul_le_mul_of_nonneg_left (p.lowBand hl) (norm_nonneg w))
  refine (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq ?_)
  ring

/-- Last two lines of (87), including the cases of zero band or high mass. -/
theorem Interaction.grouped (p : Interaction ν q L Htop u F prev w)
    (hq : 0 < q) (hl : 0 ≤ L) (hh : 0 ≤ Htop) :
    |⟪w, p.B prev p.v⟫ + ⟪w, p.B p.low p.z⟫| ≤
      1 / 2 * q * (L + Htop) * Real.sqrt (‖w‖ ^ 2 * ‖prev‖ ^ 2) := by
  have he : ‖prev‖ ^ 2 - ‖w‖ ^ 2 = ‖p.z‖ ^ 2 := (p.split hq hl hh).bandMass
  have hb : ‖p.z‖ ≤ ‖prev‖ := by
    have hb2 : ‖p.z‖ ^ 2 ≤ ‖prev‖ ^ 2 := he.ge.trans (sub_le_self _ (sq_nonneg _))
    have hs := Real.sqrt_le_sqrt hb2
    rw [Real.sqrt_sq (norm_nonneg p.z), Real.sqrt_sq (norm_nonneg prev)] at hs
    exact hs
  have hs : (L / 2 + Htop) * ‖prev‖ + L * ‖p.z‖ ≤
      3 / 2 * (L + Htop) * ‖prev‖ := by
    linarith only [mul_le_mul_of_nonneg_left hb hl, mul_nonneg hh (norm_nonneg prev)]
  have hk := kappa_nonneg p.d
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg w),
    Real.sqrt_sq (norm_nonneg prev)]
  refine (p.joint hq hl).trans ?_
  calc
    _ ≤ kappa p.d * q * ‖w‖ * (3 / 2 * (L + Htop) * ‖prev‖) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = kappa p.d * (q * ‖w‖ * (3 / 2 * (L + Htop) * ‖prev‖)) := by ring
    _ ≤ 1 / 3 * (q * ‖w‖ * (3 / 2 * (L + Htop) * ‖prev‖)) :=
      mul_le_mul_of_nonneg_right (kappa_le p.dimension) (by positivity)
    _ = _ := by ring

/-- (78) in physical time. No division by a mass, a weight or ν occurs. -/
theorem Interaction.rate (p : Interaction ν q L Htop u F prev w)
    (hq : 0 < q) (hl : 0 ≤ L) (hh : 0 ≤ Htop) :
    (2 * ⟪w, F⟫) / 2 + ν * q ^ 2 * ‖w‖ ^ 2 ≤
      1 / 2 * q * (L + Htop) * Real.sqrt (‖w‖ ^ 2 * ‖prev‖ ^ 2) := by
  calc
    _ ≤ (2 * ⟪w, F⟫) / 2 + ν * p.D := by
      rw [mul_assoc ν]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left p.coercive p.viscosity)
    _ = -(⟪w, p.B prev p.v⟫ + ⟪w, p.B p.low p.z⟫) := p.balance
    _ ≤ _ := (neg_le_abs _).trans (p.grouped hq hl hh)

end MMSMPhysical.TotalAction.Realize.R05
end
