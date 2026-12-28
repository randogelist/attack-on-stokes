import GL2FixedGap.Spine.Defs

/-! BX04. Real algebra interpreting the six directional sign tests.
The small interval is handled in homogeneous coordinates, including its endpoint. -/

set_option autoImplicit false
noncomputable section
namespace GL2FixedGap

set_option maxHeartbeats 1200000 in
private theorem cubic_ray_pos {A B C D x : ℝ}
    (hx : 0 ≤ x) (ha : 0 < A) (hd : 0 < D) (hs : 0 < negDisc A B C D) :
    0 < A*x^3 + B*x^2 + C*x + D := by
  let f : ℝ → ℝ := fun u => A*u^3 + B*u^2 + C*u + D
  have hf : Continuous f := by unfold f; fun_prop
  by_contra! h
  have hz : (0 : ℝ) ∈ Set.Icc (f x) (f 0) :=
    ⟨h, by simpa [f] using hd.le⟩
  obtain ⟨r, hr, hroot⟩ := intermediate_value_Icc' hx hf.continuousOn hz
  change A*r^3 + B*r^2 + C*r + D = 0 at hroot
  have hD : D = -(r * (C + B*r + A*r^2)) := by
    linear_combination hroot
  have hq : C + B*r + A*r^2 < 0 := by
    by_contra! hq
    apply not_le_of_gt hd
    rw [hD]
    exact neg_nonpos.mpr (mul_nonneg hr.1 hq)
  have h4 : 0 ≤ 4*A := mul_nonneg (by norm_num) ha.le
  have hfac : 4*A*(C + B*r + A*r^2) - (B + A*r)^2 ≤ 0 :=
    sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos h4 hq.le).trans (sq_nonneg _))
  apply not_le_of_gt hs
  calc
    negDisc A B C D =
        (4*A*(C + B*r + A*r^2) - (B + A*r)^2) * (3*A*r^2 + 2*B*r + C)^2 := by
      rw [hD]
      unfold negDisc
      ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hfac (sq_nonneg _)

private theorem cubic_segment_nonneg {A B C D x L : ℝ}
    (hx : 0 ≤ x) (hxL : x ≤ L) (hL : 0 < L)
    (hd : 0 < D) (hu : 0 < 3*D + C*L) (hv : 0 < 3*D + 2*C*L + B*L^2)
    (hw : 0 < D + C*L + B*L^2 + A*L^3) :
    0 ≤ A*x^3 + B*x^2 + C*x + D := by
  have hdiff := sub_nonneg.mpr hxL
  have hprod : 0 ≤ L^3 * (A*x^3 + B*x^2 + C*x + D) := by
    calc
      0 ≤ D*(L-x)^3 + (3*D+C*L)*x*(L-x)^2 +
          (3*D+2*C*L+B*L^2)*x^2*(L-x) + (D+C*L+B*L^2+A*L^3)*x^3 :=
        add_nonneg (add_nonneg (add_nonneg
          (mul_nonneg hd.le (pow_nonneg hdiff _))
          (mul_nonneg (mul_nonneg hu.le hx) (sq_nonneg _)))
          (mul_nonneg (mul_nonneg hv.le (sq_nonneg _)) hdiff))
          (mul_nonneg hw.le (pow_nonneg hx _))
      _ = L^3 * (A*x^3 + B*x^2 + C*x + D) := by ring
  by_contra! hneg
  exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg (pow_pos hL _) hneg)

/-- Convert directional sign certificates to a minorant for a strict gap
between the square roots. The coefficients B, C, D are already evaluated at y. -/
theorem cubic_bound {A B C D t x y z₀ : ℝ}
    (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < A) (hd : 0 < D)
    (h1 : 0 < negDisc A B C (D + 1000000))
    (h0 : z₀ ≤ Real.sqrt y → 0 < negDisc A B C D)
    (hs : Real.sqrt y ≤ z₀ →
      let L := (Real.sqrt y+t)^2
      0 < 3*D+C*L ∧ 0 < 3*D+2*C*L+B*L^2 ∧ 0 < D+C*L+B*L^2+A*L^3) :
    -(A*x^3+B*x^2+C*x+D) ≤ 1000000 * dirHit t x y := by
  by_cases hh : t < Real.sqrt x - Real.sqrt y
  · rw [dirHit, if_pos hh, mul_one]
    have hcap := cubic_ray_pos hx ha (show 0 < D + 1000000 from add_pos hd (by norm_num)) h1
    linarith only [hcap]
  rw [dirHit, if_neg hh, mul_zero]
  apply neg_nonpos.mpr
  rcases le_total z₀ (Real.sqrt y) with hlarge | hsmall
  · exact (cubic_ray_pos hx ha hd (h0 hlarge)).le
  · have hu : Real.sqrt x ≤ Real.sqrt y + t := by linarith only [not_lt.mp hh]
    have hxL : x ≤ (Real.sqrt y + t)^2 := by
      calc
        x = (Real.sqrt x)^2 := (Real.sq_sqrt hx).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg x) hu 2
    have hL : 0 < (Real.sqrt y + t)^2 :=
      pow_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg y) ht) 2
    obtain ⟨he₁, he₂, hb⟩ := hs hsmall
    exact cubic_segment_nonneg hx hxL hL hd he₁ he₂ hb

end GL2FixedGap
end
