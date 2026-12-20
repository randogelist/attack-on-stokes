import RHRed.PrimeBase

/-!
Direct transfer from the *same* PrimeSquareLower hypothesis. Use the
linear Abel kernel from RemoteAHVR/upstream/CyclotomicProduct.lean on
von Mangoldt itself. In the integration-by-parts argument adapted from
RemoteAHVR/upstream/ProductTransfer.lean, stop at BoundedPrimitive.
There is no need to identify a cyclotomic product or discard higher
prime powers to obtain a normalized estimate over primes alone.
-/

namespace RHRed
open Filter MeasureTheory Set GRHReorg.SignedLandau
open scoped Topology

private theorem sum_one (x : ℝ) :
    (∑ j ∈ Finset.Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt j) = classPsi 1 x := by
  have he : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [he, Finset.sum_insert (by simp : 0 ∉ Finset.Icc 1 ⌊x⌋₊)]
  rw [show ArithmeticFunction.vonMangoldt 0 = 0 by simp, zero_add, classPsi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [if_pos (show j % 1 = 1 % 1 by omega)]

theorem primeSum_integral (N : ℕ) (hN : 1 ≤ N) :
    primeSum N = ∫ t in (1 : ℝ)..(N : ℝ), classPsi 1 t := by
  let f : ℝ → ℝ := fun t => (N : ℝ) - t
  have hd (t : ℝ) : HasDerivAt f (-1 : ℝ) t := by
    simpa [f] using (hasDerivAt_id' t).const_sub (N : ℝ)
  have hdf : deriv f = (fun _ : ℝ => -1) := funext fun t => (hd t).deriv
  have hi : IntegrableOn (deriv f) (Set.Icc (1 : ℝ) (N : ℝ)) := by
    rw [hdf]
    exact continuous_const.integrableOn_Icc
  have hc : ArithmeticFunction.vonMangoldt 0 = 0 := by simp
  have hab := sum_mul_eq_sub_integral_mul₀' (fun j => ArithmeticFunction.vonMangoldt j)
    (f := f) hc N (fun t _ => (hd t).differentiableAt) hi
  rw [hdf] at hab
  rw [intervalIntegral.integral_of_le (by exact_mod_cast hN : (1 : ℝ) ≤ N)]
  simpa only [primeSum, f, sub_self, zero_mul, zero_sub, neg_one_mul, sum_one,
    MeasureTheory.integral_neg, neg_neg] using hab

/-- Work directly at x. The preceding square is within 2√x, and the
integrated Chebyshev function can only increase over the remaining gap. -/
theorem deficit_of_squares (h : PrimeSquareLower) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 1 ≤ x →
      (∫ t in (1 : ℝ)..x, t / (Nat.totient 1 : ℝ) - classPsi 1 t)
        ≤ B * x ^ (1 + (1 / 2 : ℝ)) := by
  obtain ⟨K, hK, lower⟩ := h
  refine ⟨K + 2, by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  let n := ⌊Real.sqrt x⌋₊
  have hn : 1 ≤ n := (Nat.one_le_floor_iff _).mpr (by
    simpa using Real.sqrt_le_sqrt hx)
  have hs : (n : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hu : Real.sqrt x < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsq : (n : ℝ)^2 ≤ x :=
    (pow_le_pow_left₀ (Nat.cast_nonneg n) hs 2).trans_eq (Real.sq_sqrt hx0.le)
  have hg : x - (n : ℝ)^2 ≤ 2 * Real.sqrt x := by
    calc
      _ = (Real.sqrt x - n) * (Real.sqrt x + n) := by
        nlinarith only [Real.sq_sqrt hx0.le]
      _ ≤ 1 * (2 * Real.sqrt x) := mul_le_mul (by linarith only [hu])
        (by linarith only [hs]) (by positivity) zero_le_one
      _ = _ := one_mul _
  have hcube : (n : ℝ)^3 ≤ x * Real.sqrt x := by
    rw [pow_succ]
    exact mul_le_mul hsq hs (by positivity) hx0.le
  have hd : x^2 - (n : ℝ)^4 ≤ 4 * (x * Real.sqrt x) := by
    calc
      _ = (x - (n : ℝ)^2) * (x + (n : ℝ)^2) := by ring
      _ ≤ (2 * Real.sqrt x) * (2 * x) :=
        mul_le_mul hg (by linarith only [hsq]) (by positivity) (by positivity)
      _ = _ := by ring
  have hlin : IntervalIntegrable (fun t : ℝ => t) volume 1 x :=
    continuous_id.intervalIntegrable _ _
  have hψ (a b : ℝ) : IntervalIntegrable (classPsi 1) volume a b :=
    (NativeClassEuler.classPsi_monotone 1).intervalIntegrable
  have hlow := lower n hn
  have hn2 : 1 ≤ n^2 := by simpa using Nat.pow_le_pow_left hn 2
  rw [primeSum_integral _ hn2,
    Nat.cast_pow] at hlow
  have htail : 0 ≤ ∫ t in (n : ℝ)^2..x, classPsi 1 t :=
    intervalIntegral.integral_nonneg hsq (fun t _ => NativeClassEuler.classPsi_nonneg 1 t)
  simp only [Nat.totient_one, Nat.cast_one, div_one]
  rw [intervalIntegral.integral_sub hlin (hψ 1 x),
    integral_id, one_pow, ← intervalIntegral.integral_add_adjacent_intervals
      (hψ 1 ((n : ℝ)^2)) (hψ ((n : ℝ)^2) x), Real.rpow_add hx0,
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  linarith only [hlow, htail, hd, mul_le_mul_of_nonneg_left hcube hK]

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
theorem primitive_of_integratedDeficit (M : ℕ) {β σ K : ℝ}
    (hgap : β < σ) (hσ : 0 < σ) (hK : 0 ≤ K)
    (hE : ∀ x : ℝ, 1 ≤ x →
      (∫ t in (1 : ℝ)..x, t / (Nat.totient M : ℝ) - classPsi M t) ≤ K * x ^ (1 + β)) :
    BoundedPrimitive M σ := by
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

/-- Exactly the same statement as fromPrimeSquares, using the
signed primitive directly at every exponent above one half. -/
theorem fromPrimeSquaresDirect (h : PrimeSquareLower) : _root_.RiemannHypothesis := by
  obtain ⟨K, hK, hE⟩ := deficit_of_squares h
  apply RHNative.riemannHypothesis_of_zeroFreeRightStrip
  intro s hs ht
  let σ := (s.re + 1 / 2) / 2
  have hσ : 1 / 2 < σ := by dsimp [σ]; linarith
  have hpos : 0 < σ := by linarith
  have hp := primitive_of_integratedDeficit 1 hσ hpos hK hE
  exact zeta_ne_of_primitive hpos hp s (by dsimp [σ]; linarith) ht

end RHRed
