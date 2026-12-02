import Spine.Bridges.TimeResponse
import Spine.Bridges.CellHolder

namespace AttackOnStokes.Bridges.TimeLocal
open MeasureTheory Set TimePartition TimeCuts
open scoped ENNReal Interval

noncomputable section

private theorem combine {L U V C c X : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hC : 0 ≤ C) (hc : 0 ≤ c) (hX : 0 ≤ X)
    (bound : L^2 ≤ C^2*U^(1/2:ℝ)*V^(1/2:ℝ)) (high : V ≤ c^4*X^4) :
    L ≤ (C*c*U^(1/4:ℝ))*X := by
  have ps (a : ℝ) (ha : 0 ≤ a) : (a^(1/4:ℝ))^2 = a^(1/2:ℝ) := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul ha]; norm_num
  have half : V^(1/2:ℝ) ≤ (c*X)^2 := by
    have H := Real.rpow_le_rpow hV high (by norm_num : (0:ℝ)≤1/2)
    rw [← mul_pow,← Real.rpow_natCast (c*X) 4,← Real.rpow_mul (mul_nonneg hc hX), ] at H
    norm_num at H
    exact H
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (mul_nonneg (mul_nonneg (mul_nonneg hC hc) (Real.rpow_nonneg hU _)) hX)
  have h := bound.trans (mul_le_mul_of_nonneg_left half (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hU _)))
  apply h.trans_eq
  simp only [mul_pow,ps U hU]; ring

variable {A V : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem first_zero {T : ℝ} {m : ℕ} (q : Mesh T m) {x : Data A V T} (h : x.fst=0) :
    gghCutBlock (prefixCut q) 0 x = 0 := by
  change prefixCut q 1 x-prefixCut q 0 x=0
  rw [prefix_zero,sub_zero]
  apply WithLp.ofLp_injective 2
  exact congrArg₂ Prod.mk h (first_snd q x)

private theorem interval_bounds {T : ℝ} {m : ℕ} (q : Mesh T m) (i : Fin (m+1)) : q.cut i ∈ Icc 0 T :=
  atCut_fin q i ▸ atCut_bounds q i.val

/-- A pointwise product estimate for a native response gives the required
operator on every diagonal cell, using its local fourth-power action. -/
theorem inverse [CompleteSpace A] [CompleteSpace V] {T D c κ R : ℝ} (hT : 0 < T) (hD : 0 ≤ D) (hc : 0 ≤ c)
    (hk : D*c^2 = 2*κ) (hR : 0 ≤ R) (u : Data A V T) (hu : ‖u‖≤R)
    (size : Data A V T → ℝ → ℝ) (meas : ∀ x, Measurable (size x))
    (moment : ∀ x, IntegrableOn (fun t => size x t^4) (Icc 0 T) ∧ (∫ t in Icc 0 T, size x t^4) ≤ c^4*‖x‖^4)
    (K : Data A V T →L[ℝ] Data A V T) (initial : ∀ x, (K x).fst=0)
    (response : ∀ x, ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖(K x).snd t‖ ≤ D*size u t*size x t)
    (global : ‖K‖ ≤ 2*κ*R)
    (past : ∀ (q : Mesh T (cells κ R)) i x, prefixCut q i (K x)=prefixCut q i (K (prefixCut q i x))) :
    ∃ B : Data A V T →L[ℝ] Data A V T, (∀ x, B x - K (B x)=x) ∧ (∀ x, B (x-K x)=x) ∧
      ‖B‖ ≤ 2*∑ j ∈ Finset.range (cells κ R+1), (1+4*κ*R)^j := by
  let w (t : ℝ) := size u t^4
  have I : IntervalIntegrable w volume 0 T := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (moment u).1
  have hfull : (∫ t in 0..T, w t) = ∫ t in Icc 0 T, size u t^4 := by
    rw [intervalIntegral.integral_of_le hT.le,setIntegral_congr_set (μ:=volume) Ioc_ae_eq_Icc]
  have budget : (D*c)^4*(∫ t in 0..T, w t) ≤ (2*κ*R)^4 := by
    rw [hfull,← hk]
    have H := (moment u).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu 4) (pow_nonneg hc 4))
    exact (mul_le_mul_of_nonneg_left H (pow_nonneg (mul_nonneg hD hc) 4)).trans_eq (by ring)
  obtain ⟨q,mass⟩ := smallAction hT (mul_nonneg hD hc) w I (fun t => by unfold w; positivity) budget
  apply TimeResponse.inverseOnPhysicalCuts q K global (fun i _ x => past q i x)
  intro i hi x
  let e := gghCutBlock (prefixCut q) i x
  change ‖gghCutBlock (prefixCut q) i (K e)‖ ≤ (1/2:ℝ)*‖e‖
  cases i with
  | zero =>
    rw [first_zero q (initial e),norm_zero]; positivity
  | succ j =>
    let j' : Fin (cells κ R) := ⟨j,by omega⟩
    let a := q.cut j'.castSucc; let b := q.cut j'.succ
    have ab : a ≤ b := (q.strict (Fin.castSucc_lt_succ (i:=j'))).le
    have energy : ‖gghCutBlock (prefixCut q) (j+1) (K e)‖^2 = ∫ t in Ioc a b, ‖(K e).snd t‖^2 := energy_of_force_cell q j' (K e)
    have h := CellHolder.localEnergy (interval_bounds q j'.castSucc).1 (interval_bounds q j'.succ).2 hD
      (fun t => (K e).snd t) (Lp.memLp (K e).snd) (size u) (size e) (meas u) (meas e) (moment u).1 (moment e).1 (response e)
    have hu0 : 0 ≤ ∫ t in Ioc a b, size u t^4 := integral_nonneg_of_ae (.of_forall fun _ => by positivity)
    have hv0 : 0 ≤ ∫ t in Icc 0 T, size e t^4 := integral_nonneg_of_ae (.of_forall fun _ => by positivity)
    have gain := combine hu0 hv0 hD hc (norm_nonneg e) (energy.le.trans h) (moment e).2
    have hm := mass j'
    rw [intervalIntegral.integral_of_le ab] at hm
    exact gain.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg e))

#print axioms inverse
end
end AttackOnStokes.Bridges.TimeLocal
