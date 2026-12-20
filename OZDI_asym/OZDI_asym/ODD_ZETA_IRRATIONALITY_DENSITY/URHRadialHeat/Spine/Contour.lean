import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Sparse
import Mathlib.Analysis.Analytic.Order
import Mathlib.Data.Complex.BigOperators

/-!
The precise complex remainder input in (102.3). Enumerate pairs (ρ,j)
before combining collisions. The masses are computed from analytic orders
and dyadic weights, with no freely chosen amplitude or phase.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

open Filter
open scoped Topology

def imagePole (x : ℂ × ℕ) : ℂ := pole x.2 (x.1 - 1/2)

abbrev Above (Q : ℂ → ℂ) (δ : ℝ) :=
  {x : ℂ × ℕ // Q x.1 = 0 ∧ 1 ≤ x.2 ∧ δ < (imagePole x).re}

def residueMass (Q : ℂ → ℂ) (x : ℂ × ℕ) : ℝ :=
  (analyticOrderNatAt Q x.1 : ℝ) / 2^x.2

variable {Q : ℂ → ℂ} {P : ℕ → ℝ} {δ β : ℝ}

theorem order_pos (ha : Differentiable ℂ Q) (h3 : Q 3 ≠ 0) {ρ : ℂ} (hz : Q ρ = 0) :
    0 < analyticOrderNatAt Q ρ := by
  have hf : analyticOrderAt Q ρ ≠ ⊤ := by
    intro ht
    have he := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero ρ
      (fun z => ha.analyticAt z)).mp ht
    exact h3 (congrFun he 3)
  apply Nat.pos_of_ne_zero
  intro hn
  apply (ha.analyticAt ρ).analyticOrderAt_ne_zero.mpr hz
  rw [← Nat.cast_analyticOrderNatAt hf, hn, Nat.cast_zero]

theorem image_mem (x : Above Q δ) : (imagePole x.val).re ∈ heights Q :=
  Or.inr ⟨x.val.1, x.property.1, x.val.2, x.property.2.1, rfl⟩

theorem above_nonempty (hg : Gap Q δ β) : Nonempty (Above Q δ) := by
  have hm := hg.2.2.1.1
  change β = 0 ∨ ∃ ρ : ℂ, Q ρ = 0 ∧ ∃ j : ℕ, 1 ≤ j ∧ (pole j (ρ - 1/2)).re = β at hm
  rcases hm with he | ⟨ρ,hρ,j,hj,he⟩
  · exact False.elim ((hg.1.trans hg.2.1).ne he.symm)
  exact ⟨⟨(ρ,j),hρ,hj,hg.2.1.trans_eq he.symm⟩⟩

theorem below_all (h : NoRight Q) (hd : 0 < δ) (x : Above Q δ) : False :=
  (hd.trans x.property.2.2).not_ge (((zero_top_iff Q).mpr h).2 (image_mem x))

def oscillation {b : ℕ} (e : Fin b ≃ Above Q δ) (n : ℕ) : ℂ :=
  ∑ i, (residueMass Q (e i).val : ℂ) *
    Complex.exp (((n : ℝ) : ℂ) * imagePole (e i).val)

/-- The only contour assumption here is a bound for the actual finite
pole sum, on integer times. The enumeration is allowed to be empty. -/
structure Shift (Q : ℂ → ℂ) (P : ℕ → ℝ) (δ : ℝ) where
  b : ℕ
  enumeration : Fin b ≃ Above Q δ
  estimate : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ‖(P n : ℂ) + oscillation enumeration n‖ ≤ C * Real.exp (δ * (n : ℝ))

def Contour (Q : ℂ → ℂ) (P : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ∉ heights Q → Nonempty (Shift Q P δ)

theorem oscillation_re {b : ℕ} (e : Fin b ≃ Above Q δ) (hg : Gap Q δ β) (n : ℕ) :
    (oscillation e n).re = Real.exp (β * (n : ℝ)) *
      wave (fun i => residueMass Q (e i).val) (fun i => (imagePole (e i).val).im) n := by
  rw [oscillation, Complex.re_sum, wave, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := hg.2.2.2 _ (image_mem (e i)) (e i).property.2.2.le
  rw [Complex.re_ofReal_mul, Complex.exp_re, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, h, mul_comm (n : ℝ) β]
  ring

theorem Contour.inversion (hc : Contour Q P) (ha : Differentiable ℂ Q) (h3 : Q 3 ≠ 0) :
    Inversion Q P := by
  intro δ β hg
  have hoff : δ ∉ heights Q := fun h => hg.2.1.ne (hg.2.2.2 _ h le_rfl)
  obtain ⟨W⟩ := hc δ hg.1 hoff
  let e := W.enumeration
  let a : Fin W.b → ℝ := fun i => residueMass Q (e i).val
  have hm : ∀ i, 0 < a i := by
    intro i
    exact div_pos (Nat.cast_pos.mpr (order_pos ha h3 (e i).property.1)) (pow_pos zero_lt_two _)
  obtain ⟨x⟩ := above_nonempty hg
  have hA : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => hm i)
    ⟨e.symm x, Finset.mem_univ _⟩
  obtain ⟨C,hC,hE⟩ := W.estimate
  refine ⟨⟨W.b, a, fun i => (imagePole (e i).val).im, fun i => (hm i).le,
    hA, C, hC, ?_⟩⟩
  filter_upwards [hE] with n hn
  have h := (Complex.abs_re_le_norm _).trans hn
  rw [Complex.add_re, Complex.ofReal_re, oscillation_re W.enumeration hg n] at h
  exact h

theorem Contour.quiet (hc : Contour Q P) (h : NoRight Q) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |P n| ≤ Real.exp (ε * (n : ℝ)) := by
  have hd := half_pos he
  have hoff : ε/2 ∉ heights Q := fun hm => hd.not_ge (((zero_top_iff Q).mpr h).2 hm)
  obtain ⟨W⟩ := hc _ hd hoff
  obtain ⟨C, _, hE⟩ := W.estimate
  filter_upwards [hE, absorb (C := C) zero_lt_one (half_lt_self he)] with n hn ht
  have hz : oscillation W.enumeration n = 0 :=
    Finset.sum_eq_zero fun i _ => False.elim (below_all h hd (W.enumeration i))
  have hr := (Complex.abs_re_le_norm _).trans (hn.trans ht)
  rw [hz, add_zero, Complex.ofReal_re, one_mul] at hr
  exact hr

theorem Contour.rate (hc : Contour Q P) (ha : Differentiable ℂ Q)
    (hu : ∀ ρ : ℂ, 1 < ρ.re → Q ρ ≠ 0)
    {N J : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hJ : Tendsto J atTop atTop) :
    ∃ β : ℝ, IsGreatest (heights Q) β ∧
      Tendsto (fun l => blockScore P (N l) (J l)) atTop (𝓝 β) :=
  exact_rate (discrete_of_entire ha hu) (hc.inversion ha (hu 3 (by norm_num))) hc.quiet hN hJ

#print axioms order_pos
#print axioms Contour.inversion
#print axioms Contour.rate

end Secondgen.Admission.OddURH.RadialHeat

end
