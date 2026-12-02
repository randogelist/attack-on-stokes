import ModifiedNSE.WienerConvolution
import ModifiedNSE.WienerBootstrap
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
At large viscosity a weighted sum of absolute Fourier coefficients cannot
grow above its initial budget. Each complex mode is compared with the real
solution forced by the norm of its actual nonlinear term. These scalar
solutions are differentiable even when the complex coefficients vanish.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ModifiedNSE.Wiener

noncomputable section

open Set MeasureTheory
open scoped BigOperators Interval

private def envelope (b z₀ : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℝ :=
  Real.exp (-b * t) * (z₀ + ∫ s in (0 : ℝ)..t, Real.exp (b * s) * ‖f s‖)

private theorem exp_pair (b t : ℝ) : Real.exp (-b * t) * Real.exp (b * t) = 1 := by
  rw [← Real.exp_add, show -b * t + b * t = 0 by ring, Real.exp_zero]

private theorem exp_deriv (b t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (b * s)) (Real.exp (b * t) * b) t :=
  (hasDerivAt_const_mul (x := t) b).exp

private theorem envelope_deriv (b z₀ : ℝ) {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (envelope b z₀ f) (‖f t‖ - b * envelope b z₀ f t) t := by
  have hc : Continuous (fun s : ℝ => Real.exp (b * s) * ‖f s‖) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf.norm
  have hp := ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add z₀
  refine ((exp_deriv (-b) t).fun_mul hp).congr_deriv ?_
  unfold envelope
  linear_combination ‖f t‖ * (exp_pair b t)

private theorem norm_le_envelope (b : ℝ) (z f : ℝ → ℂ) (hf : Continuous f)
    (hz : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt z (-(b : ℂ) * z s + f s) (Ici 0) s)
    {t : ℝ} (ht : 0 ≤ t) : ‖z t‖ ≤ envelope b ‖z 0‖ f t := by
  let v := fun s : ℝ => (Real.exp (b * s) : ℂ) * z s
  let r := fun s : ℝ => (Real.exp (b * s) : ℂ) * f s
  have hv (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt v (r s) (Ici 0) s := by
    refine (((exp_deriv b s).ofReal_comp.hasDerivWithinAt).fun_mul (hz s hs)).congr_deriv ?_
    dsimp only [r]
    rw [Complex.ofReal_mul]
    ring
  have hcont : ContinuousOn v (Icc 0 t) := fun s hs =>
    (hv s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hrc : Continuous r :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).mul hf
  have hFTC : (∫ s in (0 : ℝ)..t, r s) = v t - v 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont
      (fun s hs => (hv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)) (hrc.intervalIntegrable 0 t)
  have hrnorm (s : ℝ) : ‖r s‖ = Real.exp (b * s) * ‖f s‖ := by
    simp only [r, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hprom : ‖v t‖ ≤ ‖z 0‖ + ∫ s in (0 : ℝ)..t, Real.exp (b * s) * ‖f s‖ := by
    calc
      ‖v t‖ = ‖v 0 + ∫ s in (0 : ℝ)..t, r s‖ := by
        rw [hFTC]
        apply congrArg (fun u : ℂ => ‖u‖)
        abel
      _ ≤ ‖v 0‖ + ‖∫ s in (0 : ℝ)..t, r s‖ := norm_add_le _ _
      _ ≤ ‖v 0‖ + ∫ s in (0 : ℝ)..t, ‖r s‖ :=
        add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm (f := r) ht)
      _ = _ := by simp only [v, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul, hrnorm]
  calc
    ‖z t‖ = Real.exp (-b * t) * ‖v t‖ := by
      simp only [v, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        ← mul_assoc, exp_pair, one_mul]
    _ ≤ envelope b ‖z 0‖ f t := mul_le_mul_of_nonneg_left hprom (Real.exp_pos _).le

variable {d : ℕ} {ν : ℝ} {a : Coeff d}

private theorem field_continuous (g : PeriodicGalerkinTower ν a) (N : ℕ)
    (k : Mode d) (i : Fin d) : Continuous (fun t : ℝ => g.coeff N (max 0 t) k i) := by
  have hc : ContinuousOn (fun t : ℝ => g.coeff N t k i) (Ici 0) := by
    by_cases hk : k ∈ unitModes d N
    · exact fun t ht => (g.equation N t ht k hk i).continuousWithinAt
    · exact (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℂ)) (Ici 0)).congr
        (fun t ht => g.support N t ht k hk i)
  exact hc.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left 0 t)

private def forcing (g : PeriodicGalerkinTower ν a) (N : ℕ) (k : Mode d) (i : Fin d)
    (t : ℝ) : ℂ := -lerayMode k (transportMode N (g.coeff N (max 0 t)) k) i

private theorem forcing_continuous (g : PeriodicGalerkinTower ν a) (N : ℕ)
    (k : Mode d) (i : Fin d) : Continuous (forcing g N k i) := by
  classical
  have htr (j : Fin d) : Continuous (fun t : ℝ => transportMode N (g.coeff N (max 0 t)) k j) := by
    unfold transportMode
    apply continuous_finsetSum
    intro p _
    exact (((continuous_finsetSum Finset.univ (fun ℓ _ =>
      (field_continuous g N p ℓ).mul continuous_const)).mul continuous_const).mul continuous_const).mul
        (field_continuous g N (k - p) j)
  unfold forcing lerayMode
  by_cases hk : k = 0
  · simp [hk]
    exact (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  · simp only [if_neg hk]
    exact ((htr i).sub ((continuous_const.mul (continuous_finsetSum Finset.univ (fun j _ =>
      continuous_const.mul (htr j)))).div_const _)).neg

private def total (N : ℕ) (w : Mode d → ℝ) (v : Mode d → Fin d → ℝ) : ℝ :=
  ∑ k ∈ unitModes d N, w k * ∑ i : Fin d, v k i

private theorem total_mono (N : ℕ) {w : Mode d → ℝ} (hw : ∀ k, 0 ≤ w k)
    {u v : Mode d → Fin d → ℝ}
    (h : ∀ k ∈ unitModes d N, ∀ i, u k i ≤ v k i) :
    total N w u ≤ total N w v :=
  Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ => h k hk i)) (hw k))

/-- The cutoff, the time horizon and the number of interacting modes do not
enter the viscosity threshold. -/
theorem uniform_X (g : PeriodicGalerkinTower ν a) (w : Mode d → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hsub : ∀ p q : Mode d, w (p + q) ≤ w p * w q)
    {A : ℝ} (_hν : 0 ≤ ν) (hsmall : C d * A ≤ ν) (hinit : ∀ N : ℕ, X N w a ≤ A)
    (N : ℕ) {t : ℝ} (ht : 0 ≤ t) : X N w (g.coeff N t) ≤ A := by
  classical
  let m (k : Mode d) (i : Fin d) := envelope (ν * eigenvalue k)
    ‖g.coeff N 0 k i‖ (forcing g N k i)
  let mw := fun k : Mode d => w k * eigenvalue k
  let U := fun s : ℝ => total N w (fun k i => m k i s)
  let D := fun s : ℝ => total N mw (fun k i => m k i s)
  let rate := fun s : ℝ => total N w (fun k i =>
    ‖forcing g N k i s‖ - (ν * eigenvalue k) * m k i s)
  have hm (k : Mode d) (i : Fin d) (s : ℝ) : HasDerivAt (m k i)
      (‖forcing g N k i s‖ - (ν * eigenvalue k) * m k i s) s :=
    envelope_deriv _ _ (forcing_continuous g N k i) s
  have hcont (v : Mode d → ℝ) : Continuous (fun s => total N v (fun k i => m k i s)) := by
    unfold total
    apply continuous_finsetSum
    intro k _
    apply continuous_const.mul
    apply continuous_finsetSum
    intro i _
    exact continuous_iff_continuousAt.mpr (fun s => (hm k i s).continuousAt)
  have hnorm (s : ℝ) (hs : 0 ≤ s) (k : Mode d) (hk : k ∈ unitModes d N) (i : Fin d) :
      ‖g.coeff N s k i‖ ≤ m k i s := by
    refine norm_le_envelope (ν * eigenvalue k) (fun r => g.coeff N r k i)
      (forcing g N k i) (forcing_continuous g N k i) ?_ hs
    intro r hr
    simpa only [periodicGalerkinRhs, forcing, eigenvalue, mul_assoc, max_eq_right hr,
      sub_eq_add_neg] using g.equation N r hr k hk i
  have hU (s : ℝ) (hs : 0 ≤ s) : X N w (g.coeff N s) ≤ U s :=
    total_mono N hw (hnorm s hs)
  have hD (s : ℝ) (hs : 0 ≤ s) : Y N w (g.coeff N s) ≤ D s :=
    total_mono N (fun k => mul_nonneg (hw k) (eigenvalue_nonneg k)) (hnorm s hs)
  have h₀ : U 0 = X N w a := by
    dsimp only [U, total, X, mass]
    apply Finset.sum_congr rfl
    intro k hk
    apply congrArg (fun z : ℝ => w k * z)
    apply Finset.sum_congr rfl
    intro i _
    simp [m, envelope, g.initial N k i, hk]
  have hrate (s : ℝ) : HasDerivAt U (rate s) s := by
    dsimp only [U, rate, total]
    apply HasDerivAt.fun_sum
    intro k _
    apply HasDerivAt.const_mul
    exact HasDerivAt.fun_sum (fun i _ => hm k i s)
  have hbalance (s : ℝ) : rate s =
      (∑ k ∈ unitModes d N, w k * ∑ i : Fin d, ‖forcing g N k i s‖) - ν * D s := by
    calc
      rate s = ∑ k ∈ unitModes d N,
          (w k * (∑ i : Fin d, ‖forcing g N k i s‖) -
            ν * (mw k * (∑ i : Fin d, m k i s))) := by
        dsimp only [rate, total]
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [mw]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
      _ = _ := by
        dsimp only [D, total]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have habsorb (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) :
      rate s ≤ (C d * U s - ν) * D s := by
    have hforce := projected_transport_le N w (g.coeff N s) hw hsub (g.support N s hs.1.le)
    have hupper := mul_le_mul
      (mul_le_mul_of_nonneg_left (hU s hs.1.le) (C_pos d).le) (hD s hs.1.le)
      (Y_nonneg N w _ hw) (mul_nonneg (C_pos d).le ((X_nonneg N w _ hw).trans (hU s hs.1.le)))
    rw [hbalance, sub_mul]
    apply sub_le_sub_right
    simpa only [forcing, max_eq_right hs.1.le, norm_neg] using hforce.trans hupper
  have hbound := WienerBootstrap.invariant (X := U) (D := D) (rate := rate)
    ht (C_pos d).le hsmall (hcont w).continuousOn (hcont mw).continuousOn
    (fun s hs => (Y_nonneg N w _ hw).trans (hD s hs.1)) (h₀.le.trans (hinit N))
    (fun s _ => hrate s) habsorb
  exact (hU t ht).trans (hbound t ⟨ht, le_rfl⟩)

end

end ModifiedNSE.Wiener
