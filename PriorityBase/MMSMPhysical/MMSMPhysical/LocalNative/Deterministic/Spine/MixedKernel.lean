import MMSMPhysical.LocalNative.Deterministic.Spine.Products

/-!
D04. Retarded mixed kernel from the graph product with one homogeneous
input. Adapt the modulus argument of LocalNative.Spine.Heat to the
b² semigroup and remove the extra damping on [0,δ].
Capping the compensating exponential gives a uniform kernel constant.
-/

noncomputable section
open BTierLeanTreeMirror MeasureTheory Filter
open scoped ENNReal Interval Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic
open CXCore
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]

namespace Mixed

private theorem fourthRoot_pow {a : ℝ} (ha : 0 ≤ a) : fourthRoot a ^ 4 = a := by
  rw [fourthRoot, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt ha]

private theorem le_root {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 4 ≤ b) : a ≤ fourthRoot b := by
  rw [← fourthRoot_pow hb] at h
  exact le_of_not_gt fun h' => (not_lt_of_ge h)
    (pow_lt_pow_left₀ h' (show 0 ≤ fourthRoot b from Real.sqrt_nonneg _) (by decide : (4 : ℕ) ≠ 0))

variable (M : Chart d Ω) (ν : MMSM.RealViscosity)

private theorem amplitude_pos {t : ℝ} (ht : 0 ≤ t) (r : ℝ) : 0 ≤ amplitude ν t r :=
  mul_nonneg (mul_nonneg ht (Real.sqrt_nonneg _)) (Real.exp_pos _).le

def symbol (t : ℝ) : M.Symbol where
  g z := -amplitude ν (max t 0) (M.bessel z ^ 2)
  mem := by
    have hm := M.meas
    have h : Measurable (fun z => -amplitude ν (max t 0) (M.bessel z ^ 2)) := by
      unfold amplitude fourthRoot decay Chart.bessel
      fun_prop
    apply memLp_top_of_bound h.aestronglyMeasurable (fourthRoot (max t 0 / ν.val ^ 3))
    exact .of_forall fun z => by
      rw [norm_neg, Real.norm_of_nonneg (amplitude_pos ν (le_max_right _ _) _)]
      apply le_root (div_nonneg (le_max_right _ _) (pow_nonneg ν.property.le _))
      rw [amplitude_fourth ν _ (sq_nonneg _)]
      exact CXCore.heat_symbol ν.property (le_max_right _ _) (sq_nonneg _)
  even z := by simp only [Chart.bessel,M.even]

variable {M} (P : ProductFacts M)

-- Use the same normed-space instances as the HeatKernel fields below.
private def windowFlux : M.window.X →L[ℝ] M.window.X →L[ℝ] M.window.X := mixedFlux P

def D : ℝ := ‖windowFlux P‖ + 1

theorem D_pos : 0 < D P :=
  add_pos_of_nonneg_of_pos (norm_nonneg (windowFlux P)) zero_lt_one

theorem estimate (x y : M.X) : ‖mixedFlux P x y‖ ≤ D P * ‖x‖ * ‖y‖ := by
  have hb : ‖mixedFlux P x y‖ ≤ ‖windowFlux P‖ * ‖x‖ * ‖y‖ :=
    (windowFlux P).le_opNorm₂ x y
  apply hb.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)) (norm_nonneg _)

def base (t : ℝ) : M.window.X →L[ℝ] M.window.X →L[ℝ] M.window.X :=
  ((M.act (symbol M ν t)).postcomp M.X).comp (mixedFlux P)

theorem majorant (t C : ℝ) (ht : 0 ≤ t) (hc : 0 ≤ C)
    (h : ∀ r : ℝ, 0 ≤ r → t ^ 4 * r ^ 3 * Real.exp (-(ν.val * t * r)) ^ 4 ≤ C) :
    ‖base ν P t‖ ^ 4 ≤ D P ^ 4 * C := by
  have hb : ∀ z, ‖(symbol M ν t).g z‖ ≤ fourthRoot C := by
    intro z
    change ‖-amplitude ν (max t 0) (M.bessel z ^ 2)‖ ≤ _
    rw [max_eq_left ht, norm_neg, Real.norm_of_nonneg (amplitude_pos ν ht _)]
    apply le_root hc
    rw [amplitude_fourth ν t (sq_nonneg _)]
    exact h _ (sq_nonneg _)
  have hroot : 0 ≤ fourthRoot C := Real.sqrt_nonneg _
  have hxy (x y : M.X) :
      ‖M.act (symbol M ν t) (mixedFlux P x y)‖ ≤ fourthRoot C * D P * ‖x‖ * ‖y‖ := by
    refine (M.act_bound (symbol M ν t) (C := fourthRoot C) hroot hb (mixedFlux P x y)).trans ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (estimate P x y) hroot
  have hh : ‖base ν P t‖ ≤ fourthRoot C * D P :=
    (base ν P t).opNorm_le_bound₂ (mul_nonneg hroot (D_pos P).le) hxy
  exact (pow_le_pow_left₀ (base ν P t).opNorm_nonneg hh 4).trans_eq
    (by rw [mul_pow, fourthRoot_pow hc, mul_comm])

-- Use one normed group for the norm and the neighborhood filter.
private theorem tendsto_of_norm_modulus {E : Type} [NormedAddCommGroup E]
    (f : ℝ → E) (s : ℝ) (g : ℝ → ℝ) (hg : Tendsto g (𝓝 s) (𝓝 0))
    (h : ∀ t, ‖f t - f s‖ ≤ g t) : Tendsto f (𝓝 s) (𝓝 (f s)) := by
  have hz : Tendsto (fun t => ‖f t - f s‖) (𝓝 s) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
      (fun t => norm_nonneg (f t - f s)) h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hz

theorem P_continuous : Continuous (base ν P) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  let c (t : ℝ) := 4 * fourthRoot (|max t 0 - max s 0| / ν.val ^ 3)
  have hc : Continuous (fun t => c t * D P) := by unfold c fourthRoot; fun_prop
  have ht : Tendsto (fun t => c t * D P) (𝓝 s) (𝓝 0) := by
    simpa [c, fourthRoot] using hc.tendsto s
  change Tendsto (base ν P) (𝓝 s) (𝓝 (base ν P s))
  suffices hdiff : ∀ t : ℝ, ‖base ν P t - base ν P s‖ ≤ c t * D P from
    tendsto_of_norm_modulus (base ν P) s (fun t => c t * D P) ht hdiff
  intro t
  have h0 : 0 ≤ c t := by unfold c fourthRoot; positivity
  have hb (z : Ω) : ‖(symbol M ν t).g z - (symbol M ν s).g z‖ ≤ c t := by
    change ‖-amplitude ν (max t 0) (M.bessel z ^ 2) - -amplitude ν (max s 0) (M.bessel z ^ 2)‖ ≤ _
    rw [show -amplitude ν (max t 0) (M.bessel z ^ 2) - -amplitude ν (max s 0) (M.bessel z ^ 2) =
      -(amplitude ν (max t 0) (M.bessel z ^ 2) - amplitude ν (max s 0) (M.bessel z ^ 2)) by ring,
      norm_neg, Real.norm_eq_abs]
    exact amp_modulus ν s t (sq_nonneg _)
  -- Keep both input norms on the chart until the pointwise estimate is complete.
  have hxy (x y : M.X) :
      ‖M.act (symbol M ν t) (mixedFlux P x y) - M.act (symbol M ν s) (mixedFlux P x y)‖ ≤
        c t * D P * ‖x‖ * ‖y‖ := by
    refine (M.act_diff (symbol M ν t) (symbol M ν s) h0 hb (mixedFlux P x y)).trans ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (estimate P x y) h0
  exact (base ν P t - base ν P s).opNorm_le_bound₂ (mul_nonneg h0 (D_pos P).le) hxy


def cap (δ t : ℝ) := Real.exp (ν.val * min δ (max t 0))

theorem cap_pos (δ t : ℝ) : 0 < cap ν δ t := Real.exp_pos _

theorem cap_le (δ t : ℝ) : cap ν δ t ≤ Real.exp (ν.val * δ) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) ν.property.le)

theorem shift (δ t : ℝ) (ht : 0 ≤ t) (hl : t ≤ δ) (k : Ω) :
    cap ν δ t * (symbol M ν t).g k =
      -t * fourthRoot ((M.bessel k ^ 2) ^ 3) * decay ν t (M.ρ k ^ 2) := by
  have hb : M.bessel k ^ 2 = 1 + M.ρ k ^ 2 :=
    Real.sq_sqrt (by positivity)
  have he : Real.exp (ν.val * t) * decay ν t (M.bessel k ^ 2) =
      decay ν t (M.ρ k ^ 2) := by
    rw [hb,decay,decay,← Real.exp_add]
    congr 1
    ring
  change cap ν δ t * -amplitude ν (max t 0) (M.bessel k ^ 2) = _
  rw [cap,max_eq_left ht,min_eq_right hl,amplitude,← he]
  ring

end Mixed

open Mixed
variable {M : Chart d Ω}

/-- The cap is used only to obtain a global bound. On the required lag
interval the coefficient is the physical heat multiplier. -/
def mixedKernel (P : ProductFacts M) (ν : MMSM.RealViscosity) (δ : ℝ) : HeatKernel ν where
  B := M.window
  D := Real.exp (ν.val * δ) * Mixed.D P
  pos := mul_pos (Real.exp_pos _) (D_pos P)
  P t := cap ν δ t • base ν P t
  continuous := by
    have hc : Continuous (cap ν δ) := by unfold cap; fun_prop
    exact hc.smul (P_continuous ν P)
  multiplier := by
    intro t C ht hc hC
    have hscale := ContinuousLinearMap.opNorm_smul_le (cap ν δ t) (base ν P t)
    refine (pow_le_pow_left₀ (norm_nonneg _) hscale 4).trans ?_
    rw [Real.norm_of_nonneg (cap_pos ν δ t).le, mul_pow,
      mul_pow (Real.exp (ν.val * δ)),mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (cap_pos ν δ t).le (cap_le ν δ t) 4)
      (majorant ν P t C ht hc hC) (pow_nonneg (norm_nonneg _) _)
      (pow_nonneg (Real.exp_pos _).le _)

theorem mixed_ae (P : ProductFacts M) (ν : MMSM.RealViscosity)
    (δ t : ℝ) (ht : 0 ≤ t) (hl : t ≤ δ) (x y : M.X) :
    ∀ᵐ k ∂M.μ, ((show M.X from (mixedKernel P ν δ).P t x y)).val k =
      (-t * fourthRoot ((M.bessel k ^ 2) ^ 3) * decay ν t (M.ρ k ^ 2)) • (mixedFlux P x y).val k := by
  let a := M.act (symbol M ν t) (mixedFlux P x y)
  change ∀ᵐ k ∂M.μ, (cap ν δ t • a.val) k = _
  filter_upwards [Lp.coeFn_smul (cap ν δ t) a.val, M.act_ae (symbol M ν t) (mixedFlux P x y)]
    with k hs ha
  rw [hs, Pi.smul_apply]
  dsimp only [a]
  rw [ha,smul_smul,Mixed.shift (M:=M) ν δ t ht hl]

end MMSMPhysical.LocalNative.Deterministic
end
