import GGHResidualPhysical.Spine.Lattice
import GGHResidualPhysical.Spine.Stokes

/-! BX04. Scalar coordinates of the linear evolution. The input is an
L² time function, possibly discontinuous. The estimate retains dissipation
and can be summed over arbitrary finite mode sets. -/
noncomputable section
namespace GGHResidualPhysical
open GGHResidualCH GGHResidualCH.Window Set MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

namespace Stokes

def mode (α a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-(α*x)) * (a + ∫ z in (0:ℝ)..x, Real.exp (α*z) * f z)

theorem mode_zero (α a : ℝ) (f : ℝ → ℝ) : mode α a f 0 = a := by simp [mode]

variable {f : ℝ → ℝ} {t : ℝ}

theorem mode_ac (α a : ℝ) (hf : IntervalIntegrable f volume 0 t) :
    AbsolutelyContinuousOnInterval (mode α a f) 0 t := by
  have he : ContDiff ℝ 1 (fun z : ℝ => Real.exp (-(α*z))) := by fun_prop
  have hc : ContDiff ℝ 1 (fun _ : ℝ => a) := contDiff_const
  have hi : IntervalIntegrable (fun z => Real.exp (α*z) * f z) volume 0 t :=
    hf.continuousOn_mul (by fun_prop)
  exact (he.contDiffOn.absolutelyContinuousOnInterval).mul
    (hc.contDiffOn.absolutelyContinuousOnInterval.add
      (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)))

theorem mode_derivative (α a : ℝ) (ht : 0 ≤ t) (hf : IntervalIntegrable f volume 0 t) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 t),
      HasDerivAt (mode α a f) (f x - α * mode α a f x) x := by
  have hi : IntervalIntegrable (fun z => Real.exp (α*z) * f z) volume 0 t :=
    hf.continuousOn_mul (by fun_prop)
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  filter_upwards [hi.ae_hasDerivAt_integral] with x hx hx'
  have hm : x ∈ uIcc 0 t := by rw [uIcc_of_le ht]; exact Ioc_subset_Icc_self hx'
  have hd := (((hasDerivAt_id' x).const_mul α).neg.exp).mul
    ((hx hm 0 (by simp)).const_add a)
  have he : Real.exp (-(α*x)) * Real.exp (α*x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  suffices h : f x - α * mode α a f x =
      Real.exp (-(α*x)) * (-(α * 1)) *
        (a + ∫ z in (0:ℝ)..x, Real.exp (α*z) * f z) +
      Real.exp (-(α*x)) * (Real.exp (α*x) * f x) by
    rw [h]
    exact hd
  unfold mode
  linear_combination -(f x) * he

theorem mode_energy (α a : ℝ) (ht : 0 ≤ t) (hf : IntervalIntegrable f volume 0 t) :
    (∫ x in (0:ℝ)..t, 2 * (f x - α * mode α a f x) * mode α a f x) =
      mode α a f t ^ 2 - a ^ 2 := by
  have h := mode_ac α a hf
  have he := (h.mul h).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht] at he ⊢
  refine Eq.trans (integral_congr_ae ?_) (he.trans ?_)
  · filter_upwards [mode_derivative α a ht hf] with x hx
    rw [(hx.mul hx).deriv]
    ring
  · simp [Pi.mul_apply, mode_zero, sq]

/-- λ is the factor between adjacent Sobolev levels. The scalar coordinates
are measured at the middle level, so the load on the right is f / λ. -/
theorem mode_estimate {α ν r : ℝ} (a : ℝ) (ht : 0 ≤ t) (hν : 0 < ν)
    (hr : 0 < r) (ha : ν * r^2 ≤ 2*α)
    (hf : MemLp f 2 (volume.restrict (Ioc 0 t))) :
    mode α a f t ^ 2 + ν/2 * (∫ x in (0:ℝ)..t, (r * mode α a f x)^2) ≤
      a^2 + (2/ν) * ∫ x in (0:ℝ)..t, (f x / r)^2 := by
  let u := mode α a f
  have hi : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hf.integrable (by norm_num))
  have hc : ContinuousOn u (uIcc 0 t) := (mode_ac α a hi).continuousOn
  have h₂ : IntervalIntegrable (fun x => (r * u x)^2) volume 0 t :=
    ((continuousOn_const.mul hc).pow 2).intervalIntegrable
  have h₃ : IntervalIntegrable (fun x => (f x / r)^2) volume 0 t := by
    have hs : IntervalIntegrable (fun x => f x ^ 2) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hf.integrable_sq
    simp_rw [div_pow, div_eq_mul_inv]
    exact hs.mul_const ((r^2)⁻¹)
  have h₄ : IntervalIntegrable (fun x => 2 * (f x - α * u x) * u x) volume 0 t :=
    ((hi.sub ((continuousOn_const.mul hc).intervalIntegrable)).const_mul 2).mul_continuousOn hc
  have hm : (∫ x in (0:ℝ)..t, 2 * (f x - α * u x) * u x + ν/2 * (r*u x)^2) ≤
      ∫ x in (0:ℝ)..t, 2/ν * (f x / r)^2 := by
    apply intervalIntegral.integral_mono_on ht (h₄.add (h₂.const_mul _)) (h₃.const_mul _)
    intro x _
    apply bx04_absorb hν
    have e : 2 * (f x / r) * (r * u x) = 2 * f x * u x := by field_simp [hr.ne']
    rw [e]
    nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (u x))]
  rw [intervalIntegral.integral_add h₄ (h₂.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hm
  unfold u at hm
  rw [mode_energy α a ht hi] at hm
  linarith only [hm]

theorem finite_stokes {d : ℕ} (T : Finset (Lattice.Mode d)) (hT : ∀ k ∈ T, k ≠ 0)
    {ν : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) (a : Lattice.Mode d → ℝ)
    (g : Lattice.Mode d → ℝ → ℝ) (hg : ∀ k ∈ T, MemLp (g k) 2 (volume.restrict (Ioc 0 t))) :
    let u := fun k => mode (ν * Lattice.q k^2) (a k) (g k)
    (∑ k ∈ T, (u k t ^ 2 + ν/2 * ∫ x in (0:ℝ)..t, (Lattice.lam k * u k x)^2)) ≤
      ∑ k ∈ T, (a k ^ 2 + (2/ν) * ∫ x in (0:ℝ)..t, (g k x / Lattice.lam k)^2) := by
  intro u
  apply Finset.sum_le_sum
  intro k hk
  refine mode_estimate (a k) ht hν (Lattice.lam_pos k) ?_ (hg k hk)
  linarith only [mul_le_mul_of_nonneg_left (Lattice.stokes_coercive (hT k hk)) hν.le]

/-- One majorant controls every prefix and every finite band. Its tails
give uniform middle-norm convergence and square summability of the higher
norm in time. Indices may include components and both real coordinates. -/
theorem countable_stokes {ι : Type} {ν : ℝ} (hν : 0 < ν)
    (a r α : ι → ℝ) (g : ι → ℝ → ℝ)
    (hr : ∀ i, 0 < r i) (hα : ∀ i, ν * r i^2 ≤ 2 * α i)
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict (Ioc 0 t)))
    (ha : Summable (fun i => a i ^ 2))
    (hf : Summable (fun i => ∫ y in (0:ℝ)..t, (g i y / r i)^2)) :
    let u := fun i => mode (α i) (a i) (g i)
    let cap := fun i => a i^2 + 2/ν * ∫ y in (0:ℝ)..t, (g i y / r i)^2
    Summable cap ∧ ∀ x ∈ Icc 0 t,
      let e := fun i => u i x ^ 2 + ν/2 * ∫ y in (0:ℝ)..x, (r i * u i y)^2
      Summable e ∧ (∑' i, e i) ≤ (∑' i, cap i) ∧
        ∀ S : Finset ι, (∑ i ∈ S, e i) ≤ ∑ i ∈ S, cap i := by
  intro u cap
  have hc : Summable cap := ha.add (hf.mul_left _)
  refine ⟨hc, ?_⟩
  intro x hx e
  have he (i : ι) : e i ≤ cap i := by
    have hm : volume.restrict (Ioc 0 x) ≤ volume.restrict (Ioc 0 t) :=
      Measure.restrict_mono (Ioc_subset_Ioc le_rfl hx.2) le_rfl
    have h := mode_estimate (a i) hx.1 hν (hr i) (hα i) ((hg i).mono_measure hm)
    have hi : IntervalIntegrable (fun y => (g i y / r i)^2) volume 0 t := by
      have hh : IntervalIntegrable (fun y => g i y ^ 2) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (hx.1.trans hx.2)).mpr (hg i).integrable_sq
      simp_rw [div_pow, div_eq_mul_inv]
      exact hh.mul_const _
    have hl := intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Eventually.of_forall (fun _ => sq_nonneg _)) hi
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (div_nonneg two_pos.le hν.le)))
  have hn (i : ι) : 0 ≤ e i :=
    add_nonneg (sq_nonneg _) (mul_nonneg (half_pos hν).le
      (intervalIntegral.integral_nonneg hx.1 (fun _ _ => sq_nonneg _)))
  have hs : Summable e := Summable.of_nonneg_of_le hn he hc
  exact ⟨hs, hs.tsum_le_tsum he hc, fun S => Finset.sum_le_sum (fun i _ => he i)⟩

end Stokes
end GGHResidualPhysical
end
