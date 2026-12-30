import CollatzUniformPrefixBound.main
import CollatzUniformPrefixBound.Spine.Minimum

/-! Uniform power moments for the forward-orbit minimum, including the
twentieth root. The dyadic induction terminates at the finite cutoff X. -/
namespace CollatzUniformPrefixBound.Moments
open ConditionalClosure ConditionalClosure.Reciprocal20
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem close_scale {C K s g : ℝ} (hK : K * (1 - (2 : ℝ) ^ (s-g)) = C * 2^s)
    {Y : ℕ} (hY : 1 ≤ Y) (X : ℕ) :
    K * (↑(2*Y) : ℝ) ^ (s-g) * (X : ℝ) +
      (C * (Y : ℝ) ^ (-g) * (X : ℝ)) * (↑(2*Y) : ℝ) ^ s =
      K * (Y : ℝ) ^ (s-g) * (X : ℝ) := by
  have hy : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y from hY)
  have hd (u : ℝ) : (↑(2*Y) : ℝ) ^ u = (2 : ℝ) ^ u * (Y : ℝ) ^ u := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hy.le]
  have hw : (Y : ℝ) ^ (-g) * (Y : ℝ) ^ s = (Y : ℝ) ^ (s-g) := by
    rw [← Real.rpow_add hy, show -g + s = s-g by ring]
  have hc : K * (2 : ℝ) ^ (s-g) + C * 2^s = K := by
    rw [mul_sub, mul_one] at hK
    linarith only [hK]
  rw [hd (s-g), hd s]
  calc
    _ = (K * (2 : ℝ) ^ (s-g) + C * 2^s) * (Y : ℝ) ^ (s-g) * (X : ℝ) := by
      rw [← hw]
      ring
    _ = _ := by rw [hc]

/-- A fixed power tail implies a moment estimate at every smaller
nonnegative exponent. The constant is independent of both cutoffs. -/
theorem of_prefix {C s g : ℝ} (hC : 0 ≤ C) (h : PrefixTailBound C g)
    (hs : 0 ≤ s) (hsg : s < g) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ X : ℕ, (∑ n ∈ Finset.Icc 1 X, (minimum n : ℝ) ^ s) ≤ (1+K) * X) ∧
      ∀ Y X : ℕ, 1 ≤ Y → tailMoment s Y X ≤ K * (Y : ℝ) ^ (s-g) * X := by
  let K := C * (2 : ℝ)^s / (1 - (2 : ℝ) ^ (s-g))
  have hd : 0 < 1 - (2 : ℝ) ^ (s-g) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (sub_neg.mpr hsg))
  have hk : 0 ≤ K := div_nonneg
    (mul_nonneg hC (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)) hd.le
  have hK : K * (1 - (2 : ℝ) ^ (s-g)) = C * 2^s :=
    div_mul_cancel₀ _ hd.ne'
  have tail (Y X : ℕ) (hY : 1 ≤ Y) :
      tailMoment s Y X ≤ K * (Y : ℝ) ^ (s-g) * X := by
    have base (y : ℕ) (hxy : X ≤ y) :
        tailMoment s y X ≤ K * (y : ℝ) ^ (s-g) * X := by
      rw [tail_empty s hxy]
      exact mul_nonneg (mul_nonneg hk (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (Nat.cast_nonneg _)
    suffices aux : ∀ d y : ℕ, 1 ≤ y → X-y ≤ d →
        tailMoment s y X ≤ K * (y : ℝ) ^ (s-g) * X from aux (X-Y) Y hY le_rfl
    intro d
    induction d with
    | zero =>
      intro y _ hxy
      exact base y (by omega)
    | succ d ih =>
      intro y hy hxy
      by_cases he : X ≤ y
      · exact base y he
      have ht := ih (2*y) (by omega) (by omega)
      have hc := mul_le_mul_of_nonneg_right (h y X hy)
        (Real.rpow_nonneg (Nat.cast_nonneg (2*y)) s)
      exact (split_tail hs y X).trans ((add_le_add ht hc).trans_eq (close_scale hK hy X))
  refine ⟨K,hk,?_,tail⟩
  intro X
  have ht := tail 1 X le_rfl
  rw [Nat.cast_one, Real.one_rpow, mul_one] at ht
  rw [add_mul, one_mul]
  exact (full_le hs X).trans (add_le_add le_rfl ht)

theorem power_moments (s : ℝ) (hs : 0 ≤ s) (hsg : s < 5001/100000) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ X : ℕ, (∑ n ∈ Finset.Icc 1 X, (minimum n : ℝ) ^ s) ≤ (1+K) * X) ∧
      ∀ Y X : ℕ, 1 ≤ Y →
        tailMoment s Y X ≤ K * (Y : ℝ) ^ (s - 5001/100000) * X := by
  obtain ⟨C,hC,h⟩ := CollatzUniformPrefixBound.main
  exact of_prefix hC h hs hsg

theorem twentieth_root :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ X : ℕ, (∑ n ∈ Finset.Icc 1 X, (minimum n : ℝ) ^ (1/20 : ℝ)) ≤ (1+K) * X) ∧
      ∀ Y X : ℕ, 1 ≤ Y →
        tailMoment (1/20) Y X ≤ K * (Y : ℝ) ^ (-(1/100000 : ℝ)) * X := by
  simpa only [PrefixExponents.moment_gap] using
    power_moments (1/20) (by norm_num) PrefixExponents.moment_strict

#print axioms CollatzUniformPrefixBound.Moments.power_moments
#print axioms CollatzUniformPrefixBound.Moments.twentieth_root

end CollatzUniformPrefixBound.Moments
