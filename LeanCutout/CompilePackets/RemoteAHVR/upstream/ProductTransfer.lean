import ProductLower

noncomputable section

namespace NativeGRHRate

open Filter MeasureTheory Set GRHReorg.SignedLandau NativePrimeBridge
open scoped Topology

private theorem classPsi_rightContinuous (M : ℕ) (x : ℝ) :
    ContinuousWithinAt (classPsi M) (Ioi x) x := by
  have heq : classPsi M =ᶠ[𝓝[≥] x] fun _ => classPsi M x := by
    filter_upwards [(Filter.tendsto_pure.mp (tendsto_floor_right_pure_floor x))] with y hy
    have hnat : ⌊y⌋₊ = ⌊x⌋₊ := by
      simpa only [Int.floor_toNat] using congrArg Int.toNat hy
    simp only [classPsi, hnat]
  have hc : ContinuousWithinAt (classPsi M) (Ici x) x :=
    continuousWithinAt_const.congr_of_eventuallyEq heq rfl
  exact hc.mono Ioi_subset_Ici_self

/-- Boundedness of the signed primitive with the v6 weight follows by integration by parts
from an upper bound for the ordinary first integral of the class-one deficit. -/
theorem normalizedRate_of_integratedDeficit (M : ℕ) {β σ K : ℝ}
    (hβ : 0 ≤ β) (hgap : β < σ) (hσ : 1 / 2 < σ) (hσ1 : σ < 1) (hK : 0 ≤ K)
    (hE : ∀ x : ℝ, 1 ≤ x →
      (∫ t in (1 : ℝ)..x, t / (Nat.totient M : ℝ) - classPsi M t) ≤ K * x ^ (1 + β)) :
    NormalizedRate M σ := by
  let D := fun t : ℝ => t / (Nat.totient M : ℝ) - classPsi M t
  let E := fun x : ℝ => ∫ t in (1 : ℝ)..x, D t
  have hD (a b : ℝ) : IntervalIntegrable D volume a b :=
    ((continuous_id.div_const (Nat.totient M : ℝ)).intervalIntegrable a b).sub
      (NativeClassEuler.classPsi_monotone M).intervalIntegrable
  have hDm : Measurable D :=
    (measurable_id.div_const _).sub (NativeClassEuler.classPsi_measurable M)
  have hEd (x : ℝ) : HasDerivWithinAt E (D x) (Ioi x) x := by
    have hc : ContinuousWithinAt D (Ioi x) x :=
      (continuous_id.div_const (Nat.totient M : ℝ)).continuousWithinAt.sub (classPsi_rightContinuous M x)
    have hd : HasDerivWithinAt E (D x) (Ici x) x :=
      intervalIntegral.integral_hasDerivWithinAt_right (s := Ici x) (t := Ioi x) (hD 1 x)
        hDm.stronglyMeasurable.stronglyMeasurableAtFilter hc
    exact hd.mono Ioi_subset_Ici_self
  apply (normalizedRate_iff_boundedPrimitive M hσ hσ1).2
  refine ⟨K + (1 + σ) * (K * (1 / (σ - β))), ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
  let X := Real.exp v
  have hX : 1 ≤ X := Real.one_le_exp hv
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hcE : ContinuousOn E (uIcc 1 X) :=
    intervalIntegral.continuousOn_primitive_interval' (hD 1 X) left_mem_uIcc
  have hcPow (e : ℝ) : ContinuousOn (fun t : ℝ => t ^ e) (uIcc 1 X) := by
    rw [uIcc_of_le hX]
    intro t ht
    exact (Real.continuousAt_rpow_const t e (Or.inl (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
  have hwd (t : ℝ) (ht : t ∈ Ioo (min (1 : ℝ) X) (max (1 : ℝ) X)) :
      HasDerivWithinAt (fun x : ℝ => x ^ (-1 - σ))
        (-(1 + σ) * t ^ (-2 - σ)) (Ioi t) t := by
    have ht1 : 1 < t := by simpa only [min_eq_left hX] using ht.1
    have hd := (Real.hasDerivAt_rpow_const (x := t) (p := -1 - σ)
      (Or.inl (zero_lt_one.trans ht1).ne')).hasDerivWithinAt (s := Ioi t)
    simpa only [show -(1 + σ) = -1 - σ by ring, show -1 - σ - 1 = -2 - σ by ring] using hd
  have hi : (∫ t in (1 : ℝ)..X, t ^ (-1 - σ) * D t) =
      X ^ (-1 - σ) * E X - (1 : ℝ) ^ (-1 - σ) * E 1 -
        ∫ t in (1 : ℝ)..X, (-(1 + σ) * t ^ (-2 - σ)) * E t :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
      (u := fun t : ℝ => t ^ (-1 - σ)) (v := E)
      (u' := fun t : ℝ => -(1 + σ) * t ^ (-2 - σ)) (v' := D)
      (hcPow _) hcE hwd (fun t _ => hEd t)
      ((continuousOn_const.mul (hcPow _)).intervalIntegrable) (hD 1 X)
  have hparts : primitive M σ v = X ^ (-1 - σ) * E X +
      (1 + σ) * (∫ t in (1 : ℝ)..X, E t * t ^ (-2 - σ)) := by
    change (∫ t in (1 : ℝ)..X, D t * t ^ (-1 - σ)) = _
    have he1 : E 1 = 0 := intervalIntegral.integral_same
    have hswap : (∫ t in (1 : ℝ)..X, D t * t ^ (-1 - σ)) =
        (∫ t in (1 : ℝ)..X, t ^ (-1 - σ) * D t) :=
      intervalIntegral.integral_congr (fun t _ => mul_comm _ _)
    have hmove : (∫ t in (1 : ℝ)..X, (-(1 + σ) * t ^ (-2 - σ)) * E t) =
        (-(1 + σ)) * (∫ t in (1 : ℝ)..X, E t * t ^ (-2 - σ)) := by
      rw [← intervalIntegral.integral_const_mul (-(1 + σ)) (fun t : ℝ => E t * t ^ (-2 - σ))]
      exact intervalIntegral.integral_congr (fun t _ => by ring)
    rw [hswap, hi, he1, mul_zero, sub_zero, hmove]
    ring
  have hEnd : X ^ (-1 - σ) * E X ≤ K := by
    calc
      _ ≤ X ^ (-1 - σ) * (K * X ^ (1 + β)) :=
        mul_le_mul_of_nonneg_left (hE X hX) (Real.rpow_nonneg hX0.le _)
      _ = K * (X ^ (-1 - σ) * X ^ (1 + β)) := by ring
      _ = K * X ^ (β - σ) := by rw [← Real.rpow_add hX0, show -1 - σ + (1 + β) = β - σ by ring]
      _ ≤ K := mul_le_of_le_one_right hK (Real.rpow_le_one_of_one_le_of_nonpos hX (sub_neg.mpr hgap).le)
  have hI : (∫ t in (1 : ℝ)..X, E t * t ^ (-2 - σ)) ≤ K * (1 / (σ - β)) := by
    calc
      _ ≤ ∫ t in (1 : ℝ)..X, K * t ^ (β - 1 - σ) := by
        apply intervalIntegral.integral_mono_on hX (hcE.mul (hcPow _)).intervalIntegrable
          (continuousOn_const.mul (hcPow _)).intervalIntegrable
        intro t ht
        have ht0 := zero_lt_one.trans_le ht.1
        calc
          _ ≤ (K * t ^ (1 + β)) * t ^ (-2 - σ) :=
            mul_le_mul_of_nonneg_right (hE t ht.1) (Real.rpow_nonneg ht0.le _)
          _ = K * t ^ (β - 1 - σ) := by
            rw [mul_assoc, ← Real.rpow_add ht0 (1 + β) (-2 - σ),
              show 1 + β + (-2 - σ) = β - 1 - σ by ring]
          _ = _ := by simp only [Pi.mul_apply]
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (PNTRateTransfer.powerKernel_bound hgap hX) hK
  rw [hparts]
  exact add_le_add hEnd (mul_le_mul_of_nonneg_left hI (by linarith))

end NativeGRHRate

end

#print axioms NativeGRHRate.normalizedRate_of_integratedDeficit

namespace NativeGRHAmend

open NativeGRHCyclotomic NativePrimeBridge

/-- An alternative arithmetic source need only supply these product lower bounds. -/
theorem cofinalRate_of_factorialProducts
    (h : ∀ b : ℕ, ∃ j : ℕ, b ≤ j ∧ 3 ≤ j ∧
      ProductLower j.factorial ((1/2 : ℝ) + 1/(2*(j : ℝ)))) :
    CofinalNormalizedRate := by
  intro b
  obtain ⟨j,hbj,hj,hP⟩ := h b
  have hjr : (3 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hδ : (0 : ℝ) < 1/(2*(j : ℝ)) := by positivity
  have hβ : (0 : ℝ) ≤ 1/2 + 1/(2*(j : ℝ)) := by linarith
  have hrecip : (1 : ℝ)/(2*(j : ℝ)) < 1/(j : ℝ) :=
    one_div_lt_one_div_of_lt hj0 (by linarith)
  have hgap : (1/2 : ℝ) + 1/(2*(j : ℝ)) < sigma j := by
    unfold sigma
    linarith
  have hs : 1/2 < sigma j := by
    unfold sigma
    linarith [one_div_pos.mpr hj0]
  have hs1 : sigma j < 1 := by
    have hsmall : 1/(j : ℝ) < 1/2 := (div_lt_iff₀ hj0).mpr (by linarith)
    unfold sigma
    linarith
  letI : NeZero j.factorial := ⟨Nat.factorial_ne_zero j⟩
  obtain ⟨K,hK,hE⟩ := integratedDeficit_of_productLower j.factorial hβ hP
  exact ⟨j,hbj,hj,
    NativeGRHRate.normalizedRate_of_integratedDeficit j.factorial hβ hgap hs hs1 hK hE⟩

theorem nativeGRH_of_cofinalProductLower
    (h : ∀ b : ℕ, ∃ j : ℕ, b ≤ j ∧ 3 ≤ j ∧
      ProductLower j.factorial ((1/2 : ℝ) + 1/(2*(j : ℝ)))) :
    CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis :=
  PNTPolar.textbookGRH_of_normalizedRate (cofinalRate_of_factorialProducts h)

end NativeGRHAmend

#print axioms NativeGRHAmend.cofinalRate_of_factorialProducts
#print axioms NativeGRHAmend.nativeGRH_of_cofinalProductLower
