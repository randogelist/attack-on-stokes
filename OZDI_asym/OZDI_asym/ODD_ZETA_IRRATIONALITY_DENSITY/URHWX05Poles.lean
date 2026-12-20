import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Slope

/-!
# WX-05. Comparing the logarithmic jump to a finite sum of poles

At a fixed limiting ordinate only one pole can survive. All the other
terms of the finite window tend to zero. Compactness makes the resulting
error estimate uniform on the closed interval, including its endpoints.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology

def profile (X : ℕ) (y v : ℝ) : ℝ :=
  2 * (eta X / (eta X ^ 2 + (v - y)^2))

def poleSum (H : StripLFamily) (m : H.Object) (N X : ℕ) (v : ℝ) : ℝ :=
  ∑ s ∈ window H m N, (multiplicity H m s : ℝ) * profile X s.val.im v

theorem side_sub (a : ℕ → ℝ) (p : ℕ × ℝ) (t : ℝ) :
    side a p - axisPoint t = Complex.mk (a p.1) (p.2 - t) :=
  Complex.ext (add_sub_cancel_left _ _) rfl

theorem difference_re (f g : ℂ) (n : ℕ) (a u : ℝ) :
    ((f - (n : ℂ) * (Complex.mk a u)⁻¹) - (g - (n : ℂ) * (Complex.mk (-a) u)⁻¹)).re =
      (f - g).re - (n : ℝ) * (2 * (a / (a^2 + u^2))) := by
  rw [← pole_jump]
  simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero]
  ring

theorem other_profile {y t : ℝ} (h : y ≠ t) :
    Tendsto (fun p : ℕ × ℝ => profile p.1 y p.2) (nearHeight t) (𝓝 0) := by
  have ha := eta_tendsto.comp (show Tendsto Prod.fst (nearHeight t) atTop from tendsto_fst)
  have ht : Tendsto Prod.snd (nearHeight t) (𝓝 t) := tendsto_snd
  have hd : (0 : ℝ)^2 + (t - y)^2 ≠ 0 := by
    simpa using pow_ne_zero 2 (sub_ne_zero.mpr h.symm)
  have hh := (ha.div ((ha.pow 2).add ((ht.sub_const y).pow 2)) hd).const_mul 2
  rw [zero_div, mul_zero] at hh
  exact hh

variable {H : StripLFamily} {m : H.Object} {N : ℕ}

theorem point_of_window {s : Mark H m} (hs : s ∈ window H m N) :
    s.val = axisPoint s.val.im :=
  Complex.ext (sub_eq_zero.mp ((mem_window H m N s).mp hs).1) rfl

namespace EulerMatch

variable (A : EulerMatch H m)

theorem window_order {t : ℝ} (ht : |t| ≤ (N : ℝ) + 1) :
    (∑ s ∈ window H m N, if s.val.im = t then (multiplicity H m s : ℝ) else 0) =
      (A.orderAt t : ℝ) := by
  classical
  by_cases hz : A.U (axisPoint t) = 0
  · let w : Mark H m := ⟨axisPoint t, axis_mem t, (A.identify.zero_iff (axis_mem t)).mp hz⟩
    have hw : w ∈ window H m N :=
      (mem_window H m N w).mpr ⟨sub_self ((1 : ℝ)/2), ht⟩
    rw [Finset.sum_eq_single_of_mem w hw]
    · rw [if_pos (show w.val.im = t from rfl)]
      exact congrArg (fun n : ℕ => (n : ℝ)) (A.identify.order w).symm
    · intro s hs hne
      refine if_neg (fun he => hne (Subtype.ext ?_))
      exact (point_of_window hs).trans (congrArg axisPoint he)
  · have ho : A.orderAt t = 0 := by
      change analyticOrderNatAt A.U (axisPoint t) = 0
      by_contra hn
      exact hz (apply_eq_zero_of_analyticOrderNatAt_ne_zero hn)
    rw [ho, Nat.cast_zero]
    refine Finset.sum_eq_zero fun s hs => if_neg (fun he => hz ?_)
    have heq : s.val = axisPoint t := (point_of_window hs).trans (congrArg axisPoint he)
    rw [← heq]
    exact (A.identify.zero_iff s.property.1).mpr s.property.2

theorem pole_remainder {t : ℝ} (ht : |t| ≤ (N : ℝ) + 1) :
    Tendsto (fun p : ℕ × ℝ => poleSum H m N p.1 p.2 - (A.orderAt t : ℝ) * profile p.1 t p.2)
      (nearHeight t) (𝓝 0) := by
  let f (s : Mark H m) (p : ℕ × ℝ) :=
    (multiplicity H m s : ℝ) * profile p.1 s.val.im p.2 -
      (if s.val.im = t then (multiplicity H m s : ℝ) else 0) * profile p.1 t p.2
  have h : ∀ s ∈ window H m N, Tendsto (f s) (nearHeight t) (𝓝 0) := by
    intro s _
    by_cases he : s.val.im = t
    · have hzero : f s = fun _ => 0 := by
        funext p
        simp [f, he]
      rw [hzero]
      exact tendsto_const_nhds
    · simpa only [f, if_neg he, zero_mul, sub_zero, mul_zero] using
        (other_profile he).const_mul (multiplicity H m s : ℝ)
  have hs := tendsto_finsetSum (f := f) (a := fun _ => (0 : ℝ)) (window H m N) h
  simp only [Finset.sum_const_zero] at hs
  refine hs.congr' (Eventually.of_forall fun p => ?_)
  simp only [f, Finset.sum_sub_distrib, ← Finset.sum_mul, A.window_order ht, poleSum]

theorem jump_remainder (hj : A.GeometricJets) (t : ℝ) :
    Tendsto (fun p : ℕ × ℝ => A.data.jump p.1 p.2 - (A.orderAt t : ℝ) * profile p.1 t p.2)
      (nearHeight t) (𝓝 0) := by
  obtain ⟨c, h⟩ := A.removed_slope hj t
  have hd := (h _ right_side).sub (h _ left_side)
  rw [sub_self] at hd
  refine ((Complex.continuous_re.tendsto 0).comp hd).congr' ?_
  refine Eventually.of_forall fun p => ?_
  change ((A.data.slope p.1 (side eta p) -
        (A.orderAt t : ℂ) * (side eta p - axisPoint t)⁻¹) -
      (A.data.slope p.1 (side (fun X => -eta X) p) -
        (A.orderAt t : ℂ) * (side (fun X => -eta X) p - axisPoint t)⁻¹)).re = _
  rw [side_sub, side_sub]
  exact difference_re _ _ _ _ _

theorem jump_local (hj : A.GeometricJets) {t : ℝ} (ht : |t| ≤ (N : ℝ) + 1) :
    Tendsto (fun p : ℕ × ℝ => A.data.jump p.1 p.2 - poleSum H m N p.1 p.2)
      (nearHeight t) (𝓝 0) := by
  have h := (A.jump_remainder hj t).sub (A.pole_remainder ht)
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun p => ?_)
  exact sub_sub_sub_cancel_right _ _ _

private theorem uniform_of_local {K : Set ℝ} (hK : IsCompact K) (f : ℕ × ℝ → ℝ)
    (hf : ∀ t ∈ K, Tendsto f (nearHeight t) (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in atTop, ∀ v ∈ K, |f (X, v)| < ε := by
  have h : ∀ᶠ p in atTop ×ˢ 𝓝ˢ K, |f p| < ε := by
    rw [Filter.eventually_iff]
    apply hK.mem_prod_nhdsSet_of_forall
    intro t ht
    rw [← Filter.eventually_iff]
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp (hf t ht) ε he
  exact h.curry.mono fun _ hx v hv => hx.self_of_nhdsSet v hv

theorem jump_uniform (hj : A.GeometricJets) (N : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X in atTop, ∀ v : ℝ, |v| ≤ (N : ℝ) + 1 →
      |A.data.jump X v - poleSum H m N X v| < ε := by
  have h := uniform_of_local (K := Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1)) isCompact_Icc
    (fun p => A.data.jump p.1 p.2 - poleSum H m N p.1 p.2)
    (fun t ht => A.jump_local hj (N := N) (t := t) (abs_le.mpr ht)) he
  exact h.mono fun _ hx v hv => hx v (abs_le.mp hv)

end EulerMatch

end Secondgen.Admission.OddURH.WX05

end
