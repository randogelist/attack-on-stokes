import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! A conditional enstrophy inequality on a closed time interval. -/

namespace PriorityBase.EnstrophyBootstrap
open Set MeasureTheory

/-- Absorption at the small-enstrophy threshold followed by Young's inequality.
Only the coefficient of the cubic term needs a sign hypothesis. -/
theorem absorb_enstrophy {ν C δ X Z b e' : ℝ} (hν : 0 < ν) (hC : 0 ≤ C)
    (hX : X ≤ δ) (hδ : C * δ ≤ ν / 4)
    (henergy : e' / 2 + ν * Z ^ 2 ≤ C * X * Z ^ 2 + b * X * Z) :
    e' + ν * Z ^ 2 ≤ 2 * b ^ 2 * X ^ 2 / ν := by
  have hc : C * X ≤ ν / 4 := (mul_le_mul_of_nonneg_left hX hC).trans hδ
  apply (le_div_iff₀ hν).mpr
  nlinarith only [mul_le_mul_of_nonneg_right henergy hν.le,
    mul_le_mul_of_nonneg_right hc (mul_nonneg hν.le (sq_nonneg Z)),
    sq_nonneg (ν * Z - 2 * b * X)]

private theorem primitive_deriv {f : ℝ → ℝ} {T x : ℝ} (hf : ContinuousOn f (Icc 0 T))
    (hx : x ∈ Ioo 0 T) : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, f s) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable_of_Icc hx.1.le (hf.mono (Icc_subset_Icc_right hx.2.le)))
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Icc_self) x hx)
    (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))

private theorem primitive_continuousOn {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hf : ContinuousOn f (Icc 0 t)) :
    ContinuousOn (fun x => ∫ s in (0 : ℝ)..x, f s) (Icc 0 t) := by
  rw [← uIcc_of_le ht] at hf ⊢
  exact intervalIntegral.continuousOn_primitive_interval hf.integrableOn_Icc

/-- If the differential inequality holds below the barrier, a strictly small
initial value keeps enstrophy below it throughout the interval. The same
integrating factor controls total dissipation up to every time in the interval. -/
theorem below_barrier {T ν barrier : ℝ} {e e' b z : ℝ → ℝ}
    (hν : 0 ≤ ν) (he₀ : 0 ≤ e 0)
    (he : ContinuousOn e (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hz : ContinuousOn z (Icc 0 T))
    (hb₀ : ∀ t ∈ Icc 0 T, 0 ≤ b t) (hz₀ : ∀ t ∈ Icc 0 T, 0 ≤ z t)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt e (e' t) t)
    (henergy : ∀ t ∈ Ioo 0 T, e t < barrier → e' t + ν * z t ≤ b t * e t)
    (hsmall : e 0 * Real.exp (∫ t in (0:ℝ)..T, b t) < barrier) :
    ∀ t ∈ Icc 0 T, e t < barrier ∧
      e t + ν * (∫ s in (0:ℝ)..t, z s) ≤ e 0 * Real.exp (∫ s in (0:ℝ)..t, b s) := by
  let A (t : ℝ) := ∫ s in (0:ℝ)..t, b s
  let D (t : ℝ) := ∫ s in (0:ℝ)..t, z s
  have Dnonneg (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ D t :=
    intervalIntegral.integral_nonneg ht.1 fun s hs => hz₀ s ⟨hs.1, hs.2.trans ht.2⟩
  have Amono (t : ℝ) (ht : t ∈ Icc 0 T) : A t ≤ A T := by
    have hz' := intervalIntegral.integral_nonneg (μ := volume) ht.2 (fun s hs => hb₀ s ⟨ht.1.trans hs.1,hs.2⟩)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (ContinuousOn.intervalIntegrable_of_Icc ht.1 (hb.mono (Icc_subset_Icc_right ht.2)))
      (ContinuousOn.intervalIntegrable_of_Icc ht.2 (hb.mono (Icc_subset_Icc_left ht.1)))
    dsimp [A]
    linarith
  let F (t : ℝ) := (e t + ν * D t) * Real.exp (-A t)
  have short (t : ℝ) (ht : t ∈ Icc 0 T) (good : ∀ x ∈ Ioo 0 t, e x < barrier) :
      e t + ν * D t ≤ e 0 * Real.exp (A t) := by
    have cD : ContinuousOn D (Icc 0 t) :=
      primitive_continuousOn ht.1 (hz.mono (Icc_subset_Icc_right ht.2))
    have cA : ContinuousOn A (Icc 0 t) :=
      primitive_continuousOn ht.1 (hb.mono (Icc_subset_Icc_right ht.2))
    have cF : ContinuousOn F (Icc 0 t) :=
      ((he.mono (Icc_subset_Icc_right ht.2)).add (continuousOn_const.mul cD)).mul
        (Real.continuous_exp.comp_continuousOn cA.neg)
    let G (x : ℝ) := (e' x + ν * z x) * Real.exp (-A x) +
        (e x + ν * D x) * (Real.exp (-A x) * -b x)
    have anti : AntitoneOn F (Icc 0 t) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := G) (convex_Icc 0 t) cF
      · intro x hx
        rw [interior_Icc] at hx
        have hxT : x ∈ Ioo 0 T := ⟨hx.1, hx.2.trans_le ht.2⟩
        exact (((hderiv x hxT).add ((primitive_deriv hz hxT).const_mul ν)).mul
          (primitive_deriv hb hxT).neg.exp).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hxT : x ∈ Ioo 0 T := ⟨hx.1, hx.2.trans_le ht.2⟩
        have he' := henergy x hxT (good x hx)
        have hprod : 0 ≤ b x * (ν * D x) :=
          mul_nonneg (hb₀ x ⟨hxT.1.le, hxT.2.le⟩) (mul_nonneg hν (Dnonneg x ⟨hxT.1.le, hxT.2.le⟩))
        have bound : e' x + ν * z x - (e x + ν * D x) * b x ≤ 0 := by
          nlinarith only [he', hprod]
        dsimp only [G]
        nlinarith only [mul_nonpos_of_nonpos_of_nonneg bound (Real.exp_nonneg (-A x))]
    have hF := anti (show 0 ∈ Icc (0:ℝ) t from ⟨le_rfl,ht.1⟩)
      (show t ∈ Icc (0:ℝ) t from ⟨ht.1,le_rfl⟩) ht.1
    have F0 : F 0 = e 0 := by simp [F, A, D]
    rw [F0] at hF
    change (e t + ν * D t) * Real.exp (-A t) ≤ e 0 at hF
    rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hF
  have small (t : ℝ) (ht : t ∈ Icc 0 T) (good : ∀ x ∈ Ioo 0 t, e x < barrier) : e t < barrier := by
    apply lt_of_le_of_lt _ hsmall
    calc
      e t ≤ e t + ν * D t := le_add_of_nonneg_right (mul_nonneg hν (Dnonneg t ht))
      _ ≤ e 0 * Real.exp (A t) := short t ht good
      _ ≤ e 0 * Real.exp (A T) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Amono t ht)) he₀
  have allSmall : ∀ t ∈ Icc 0 T, e t < barrier := by
    intro t ht
    by_contra! hbad
    let bad := {x ∈ Icc 0 T | barrier ≤ e x}
    have closed : IsClosed bad := isClosed_Icc.isClosed_le continuousOn_const he
    have compact : IsCompact bad := isCompact_Icc.of_isClosed_subset closed (fun _ hx => hx.1)
    obtain ⟨s, hs⟩ := compact.exists_isLeast ⟨t, ht, hbad⟩
    apply (not_lt.mpr hs.1.2) (small s hs.1.1 ?_)
    intro x hx
    by_contra! hxe
    exact (not_le.mpr hx.2) (hs.2 ⟨⟨hx.1.le,hx.2.le.trans hs.1.1.2⟩,hxe⟩)
  intro t ht
  exact ⟨allSmall t ht, short t ht (fun x hx => allSmall x ⟨hx.1.le, hx.2.le.trans ht.2⟩)⟩

end PriorityBase.EnstrophyBootstrap
