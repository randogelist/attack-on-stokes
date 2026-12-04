import Spine.Bridges.O2PeriodicWindowBalance

/-!
# O2: bounded spectral caps, kinetic defect and all-high residual

These are the elementary cap and monotone-limit bridges supporting
endpoints/O2_PERIODIC_CAPPED_HIGH_HIGH_HIGH.md. The cap keeps the native
extended nonnegative Fourier charge and never totalizes a divergent norm.

The actual capped weighted balance, trilinear mixed-work estimates and
all-high depletion are not supplied as native theorems here. The scalar
defect absorption theorem deliberately exposes the balance and residual
inequalities. No native compiler or certification receipt is claimed.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace AttackOnStokes.Bridges.O2PeriodicCappedEnergyCore

open MeasureTheory Set Filter
open scoped ENNReal BigOperators
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open O2PeriodicSignedWork O2PeriodicLateWindow

noncomputable section

def capWeight (q : ℕ) (R r : ℝ) : ℝ := min (r^q) (R^q)

def deficitWeight (q : ℕ) (R r : ℝ) : ℝ := R^q-capWeight q R r

theorem cap_nonneg (q : ℕ) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) :
    0 ≤ capWeight q R r :=
  le_min (pow_nonneg hr _) (pow_nonneg hR _)

theorem deficit_nonneg (q : ℕ) (R r : ℝ) : 0 ≤ deficitWeight q R r :=
  sub_nonneg.mpr (min_le_right _ _)

theorem cap_split (q : ℕ) (R r : ℝ) :
    capWeight q R r + deficitWeight q R r = R^q := by
  unfold deficitWeight
  ring

theorem cap_exact (q : ℕ) {R r : ℝ} (hr : 0 ≤ r) (h : r ≤ R) :
    capWeight q R r = r^q :=
  min_eq_left (pow_le_pow_left₀ hr h _)

theorem cap_mono (q : ℕ) {R S r : ℝ} (hR : 0 ≤ R) (h : R ≤ S) :
    capWeight q R r ≤ capWeight q S r :=
  min_le_min le_rfl (pow_le_pow_left₀ hR h _)

/-- The ratio estimate for a finite Fourier shift is uniform in the
cap radius. It uses only the nonsharp nonzero lattice gap one. -/
theorem cap_shift (q : ℕ) {R r s h : ℝ}
    (hR : 0 ≤ R) (hr : 0 ≤ r) (hs : 1 ≤ s) (hh : 0 ≤ h)
    (tri : r ≤ s+h) :
    capWeight q R r ≤ (1+h)^q*capWeight q R s := by
  have ht : r ≤ (1+h)*s := by
    nlinarith only [tri,mul_nonneg hh (sub_nonneg.mpr hs)]
  have H : r^q ≤ (1+h)^q*s^q := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hr ht _
  have K : R^q ≤ (1+h)^q*R^q :=
    le_mul_of_one_le_left (pow_nonneg hR _) (one_le_pow₀ (by linarith))
  unfold capWeight
  by_cases b : s^q ≤ R^q
  · rw [min_eq_left b]
    exact (min_le_left _ _).trans H
  · rw [min_eq_right (le_of_not_ge b)]
    exact (min_le_right _ _).trans K

/-- The weighted absorption estimate survives the cap, even at
frequencies above it. This is a signed scalar comparison, not a
claim that the uncapped high-order energy is finite. -/
theorem capped_time_absorption (q : ℕ) {ν t R r : ℝ}
    (hν : 0 < ν) (hR : 0 ≤ R) (hr : 0 ≤ r)
    (ht : t ∈ Icc (0:ℝ) 1) :
    momentRate q 1 t*capWeight q R r ≤
      ν*momentWeight q 1 t*(r^2*capWeight q R r)+weightError q ν 1 := by
  let c := momentRate q 1 t-ν*momentWeight q 1 t*r^2
  have hfull := time_weight_absorption q hν (by norm_num : 0<(1:ℝ)) ht hr
  have hfull' : c*r^q ≤ weightError q ν 1 := by
    dsimp [c]
    rw [pow_add] at hfull
    linarith only [hfull]
  have herror : 0 ≤ weightError q ν 1 := by unfold weightError; positivity
  have H : c*capWeight q R r ≤ weightError q ν 1 := by
    by_cases hc : 0 ≤ c
    · exact (mul_le_mul_of_nonneg_left (min_le_left (r^q) (R^q)) hc).trans hfull'
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc)
        (cap_nonneg q hR hr)).trans herror
  dsimp only [c] at H
  linarith only [H]

/-- Retain the favorable weighted kinetic defect in the relative
absorption inequality. The coefficient lambda will be R^q. -/
theorem absorb_with_defect {ν θ η λ A V E M H ε : ℝ}
    (balance : ν*V+λ*A ≤ E+M+H)
    (mixed : M ≤ θ*ν*V)
    (high : H-λ*A ≤ η*ν*V+ε) :
    (1-θ-η)*ν*V ≤ E+ε := by
  linarith only [balance,mixed,high]

def cappedCharge (d q : ℕ) (R : ℝ) (u : Field (periodic d)) : ℝ≥0∞ :=
  ∑' k : Lattice d, if k=0 then 0 else
    ENNReal.ofReal (waveRadius d k^2*capWeight q R (waveRadius d k)*
      ‖torusFourier d u k‖^2)

/-- The finite critical sum is dominated by the full capped charge
once the cap contains that finite frequency set. -/
theorem finiteSq_le_capped (d q : ℕ) (F : Finset (Lattice d))
    (u : Field (periodic d)) {R : ℝ}
    (cover : ∀ k ∈ F, waveRadius d k ≤ R) :
    ENNReal.ofReal (finiteSq d (q+2) F u) ≤ cappedCharge d q R u := by
  classical
  unfold finiteSq cappedCharge
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => modeSq_nonneg d (q+2) u k),
    ENNReal.tsum_eq_iSup_sum]
  apply le_iSup_of_le F
  apply Finset.sum_le_sum
  intro k hk
  by_cases hz : k=0
  · simp [modeSq,hz]
  · simp only [modeSq,hz,if_false]
    rw [cap_exact q (waveRadius_nonneg d k) (cover k hk)]
    congr 1
    rw [pow_add]
    ring

/-- Cofinal caps suffice for the native infinite critical integral.
This uses finite nonnegative Fourier sums, even if the uncapped
critical charge is initially infinite. -/
theorem full_window_of_cofinal_caps {d q : ℕ}
    (u : ℝ → Field (periodic d)) (I : Set ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hi : ∀ F : Finset (Lattice d),
      IntegrableOn (fun t => finiteSq d (q+2) F (u t)) I)
    (caps : ∀ R₀ : ℝ, 1 ≤ R₀ → ∃ R : ℝ, R₀ ≤ R ∧
      (∫⁻ t in I, cappedCharge d q R (u t)) ≤ ENNReal.ofReal B) :
    (∫⁻ t in I, torusSq d (q+2) (u t)) ≤ ENNReal.ofReal B := by
  classical
  apply full_window_cap u I B hi
  intro F
  let R₀ : ℝ := 1+∑ k ∈ F, waveRadius d k
  have hR₀ : 1 ≤ R₀ := by
    dsimp [R₀]
    linarith only [Finset.sum_nonneg (s:=F) (fun k _ => waveRadius_nonneg d k)]
  obtain ⟨R,hR,cap⟩ := caps R₀ hR₀
  have cover (k : Lattice d) (hk : k ∈ F) : waveRadius d k ≤ R := by
    have H := Finset.single_le_sum (f:=fun k : Lattice d => waveRadius d k)
      (fun j _ => waveRadius_nonneg d j) hk
    dsimp only [R₀] at hR
    linarith only [H,hR]
  have H : ENNReal.ofReal (∫ t in I, finiteSq d (q+2) F (u t)) ≤ ENNReal.ofReal B := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi F)
      (.of_forall fun t => finiteSq_nonneg d (q+2) F (u t))]
    exact (lintegral_mono (fun t => finiteSq_le_capped d q F (u t) cover)).trans cap
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp H

#check @cap_shift
#check @capped_time_absorption
#check @absorb_with_defect
#check @full_window_of_cofinal_caps

end
end AttackOnStokes.Bridges.O2PeriodicCappedEnergyCore
