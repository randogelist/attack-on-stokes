import XRegular.QFAEquivalence3

/-! Cubic enstrophy growth and the finite kinetic energy budget on the whole space. -/
namespace AttackOnStokes.QFAEquivalence3

open Set MeasureTheory MethbokeAddon.QuasiFeffermanA QFA.Representation
open scoped Interval Topology

/-- Sharp scalar absorption after estimating the convection term by
a velocity bound times the gradient and Laplacian norms. -/
theorem optimized_cubic_absorption {x y A ν : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : 0 ≤ A) (hν : 0 < ν) :
    2 * A * x ^ 3 * y ^ 3 - 2 * ν * y ^ 4 ≤
      27 * A ^ 4 / (128 * ν ^ 3) * (x ^ 4) ^ 3 := by
  let c := A * x ^ 3 / ν
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hp := mul_nonneg (sq_nonneg (4 * y - 3 * c))
    (show 0 ≤ 16 * y^2 + 8 * y * c + 3 * c^2 by positivity)
  have he : c * y^3 ≤ y^4 + 27/256 * c^4 := by nlinarith only [hp]
  dsimp only [c] at he
  field_simp [hν.ne'] at he ⊢
  nlinarith only [he]

private theorem reciprocal_of_driven_growth {D Z d : ℝ → ℝ} {a b K ε : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hε : 0 < ε)
    (hco : ContinuousOn D (Icc a b)) (hn : ∀ t ∈ Icc a b, 0 ≤ D t)
    (hzo : ContinuousOn Z (Icc a b)) (hnZ : ∀ t ∈ Icc a b, 0 ≤ Z t)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt D (d t) t)
    (hg : ∀ t ∈ Ioo a b, d t ≤ K * Z t * (D t)^2) :
    (D a + ε)⁻¹ ≤ (D b + ε)⁻¹ + K * ∫ t in a..b, Z t := by
  have hi : IntervalIntegrable Z volume a b := hzo.intervalIntegrable_of_Icc hab
  let P (t : ℝ) := ∫ s in a..t, Z s
  have hPc : ContinuousOn P (Icc a b) := by
    simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval' hi
      (left_mem_uIcc : a ∈ uIcc a b)
  have hP (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt P (Z t) t := by
    have hc' := hzo.mono Ioo_subset_Icc_self
    have him : IntervalIntegrable Z volume a t := (hzo.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    exact intervalIntegral.integral_hasDerivAt_right him
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc' t ht)
      (hc'.continuousAt (Ioo_mem_nhds ht.1 ht.2))
  have hpositive (t : ℝ) (ht : t ∈ Icc a b) : 0 < D t + ε := add_pos_of_nonneg_of_pos (hn t ht) hε
  let F (t : ℝ) := (D t + ε)⁻¹ + K * P t
  have hF (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt F (-(d t) / (D t + ε)^2 + K*Z t) t := by
    exact (((hd t ht).add_const ε).inv (hpositive t (Ioo_subset_Icc_self ht)).ne').add ((hP t ht).const_mul K)
  have hmono : MonotoneOn F (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (((hco.add continuousOn_const).inv₀ (fun t ht => (hpositive t ht).ne')).add (continuousOn_const.mul hPc))
    · intro t ht
      rw [interior_Icc] at ht
      exact (hF t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      change 0 ≤ deriv F t
      rw [(hF t ht).deriv]
      have hpos := hpositive t (Ioo_subset_Icc_self ht)
      have hdpos := hn t (Ioo_subset_Icc_self ht)
      have hcub := hg t ht
      have hh : d t ≤ K * Z t * (D t + ε)^2 := by
        apply hcub.trans
        have hsq := pow_le_pow_left₀ hdpos (le_add_of_nonneg_right hε.le) 2
        exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hK (hnZ t (Ioo_subset_Icc_self ht)))
      rw [neg_div]
      linarith only [(div_le_iff₀ (sq_pos_of_pos hpos)).mpr hh]
  have hst := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simpa only [F, P, intervalIntegral.integral_same, mul_zero, add_zero] using hst

/-- Strict smallness leaves one fixed positive reciprocal-enstrophy margin. -/
theorem exists_reciprocal_margin {K M d : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hsmall : K*M*d < 1) : ∃ ε : ℝ, 0 < ε ∧ 0 < (d+ε)⁻¹ - K*M := by
  obtain ⟨R, hR, hcap⟩ : ∃ R : ℝ, d < R ∧ K*M*R < 1 := by
    rcases (mul_nonneg hK hM).eq_or_lt with hz | hp
    · exact ⟨d + 1, lt_add_one _, by rw [← hz, zero_mul]; norm_num⟩
    · have hlt : d < 1 / (K*M) := (lt_div_iff₀ hp).mpr (by simpa only [mul_comm (d)] using hsmall)
      obtain ⟨R, hR, hcap⟩ := exists_between hlt
      exact ⟨R, hR, by simpa only [mul_comm R] using (lt_div_iff₀ hp).mp hcap⟩
  refine ⟨R-d, sub_pos.mpr hR, ?_⟩
  rw [show d + (R-d) = R by ring]
  exact sub_pos.mpr (by simpa only [one_div] using (lt_div_iff₀ (hd.trans_lt hR)).mpr hcap)

private theorem bound_of_reciprocal {d ε m : ℝ} (hd : 0 ≤ d) (hε : 0 < ε)
    (hm : 0 < m) (h : m ≤ (d+ε)⁻¹) : d ≤ m⁻¹ := by
  have hp := add_pos_of_nonneg_of_pos hd hε
  have := (le_div_iff₀ hp).mp (show m ≤ 1 / (d+ε) by simpa only [one_div] using h)
  exact (le_add_of_nonneg_right hε.le).trans (by
    rw [← one_div]
    exact (le_div_iff₀ hm).mpr (by linarith only [this]))

/-- A cubic differential inequality prevents enstrophy blowup when the
restart enstrophy times the remaining dissipation budget is small enough.
One bound works for every later time before the end of the given front. -/
theorem enstrophy_bounded_of_cubic_budget {D d : ℝ → ℝ} {a T K M : ℝ} (ha : a < T)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hsmall : K*M*D a < 1)
    (hc : ContinuousOn D (Ico a T)) (hn : ∀ t ∈ Ico a T, 0 ≤ D t)
    (hd : ∀ t ∈ Ioo a T, HasDerivAt D (d t) t)
    (hg : ∀ t ∈ Ioo a T, d t ≤ K*(D t)^3)
    (hbudget : ∀ b ∈ Ico a T, (∫ t in a..b, D t) ≤ M) :
    ∃ B : ℝ, ∀ b ∈ Ico a T, D b ≤ B := by
  obtain ⟨ε,hε,hm⟩ := exists_reciprocal_margin hK hM (hn a ⟨le_rfl, ha⟩) hsmall
  refine ⟨((D a+ε)⁻¹ - K*M)⁻¹, ?_⟩
  intro b hb
  have sub : Icc a b ⊆ Ico a T := fun _ h => ⟨h.1, h.2.trans_lt hb.2⟩
  have rr := reciprocal_of_driven_growth hb.1 hK hε (hc.mono sub) (fun t ht => hn t (sub ht))
    (hc.mono sub) (fun t ht => hn t (sub ht)) (fun t ht => hd t ⟨ht.1,ht.2.trans hb.2⟩)
    (fun t ht => (hg t ⟨ht.1,ht.2.trans hb.2⟩).trans_eq (by ring))
  exact bound_of_reciprocal (hn b hb) hε hm (by linarith only [rr,mul_le_mul_of_nonneg_left (hbudget b hb) hK])

/-- The reciprocal bound keeps the integral of the enstrophy actually used.
It can therefore be iterated over consecutive mild windows. -/
theorem reciprocal_of_integrated_cubic {D : ℝ → ℝ} {a b K ε : ℝ} (hab : a ≤ b)
    (hK : 0 ≤ K) (hε : 0 < ε) (hc : ContinuousOn D (Icc a b)) (hn : ∀ t ∈ Icc a b, 0 ≤ D t)
    (hg : ∀ t ∈ Icc a b, D t ≤ D a + K * ∫ s in a..t, D s ^ 3) :
    (D a + ε)⁻¹ ≤ (D b + ε)⁻¹ + K * ∫ t in a..b, D t := by
  let Y (b : ℝ) := D a + K * ∫ t in a..b, D t ^ 3
  have hYa : Y a = D a := by simp [Y]
  have hdom (t : ℝ) (ht : t ∈ Icc a b) : D t ≤ Y t := hg t ht
  have cubic := hc.pow 3
  have intg : IntervalIntegrable (fun t => D t ^ 3) volume a b := cubic.intervalIntegrable_of_Icc hab
  have prim := intervalIntegral.continuousOn_primitive_interval' intg (a := a) left_mem_uIcc
  rw [uIcc_of_le hab] at prim
  have hcont : ContinuousOn Y (Icc a b) := continuousOn_const.add (continuousOn_const.mul prim)
  have hder (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt Y (K * (D t)^3) t := by
    have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2.le
    have intg : IntervalIntegrable (fun t => D t ^ 3) volume a t := (cubic.mono sub).intervalIntegrable_of_Icc ht.1.le
    have localc := cubic.mono Ioo_subset_Icc_self
    exact ((intervalIntegral.integral_hasDerivAt_right intg
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo localc t ht)
      (localc.continuousAt (Ioo_mem_nhds ht.1 ht.2))).const_mul K).const_add (D a)
  have growth (t : ℝ) (ht : t ∈ Ioo a b) : K * D t ^ 3 ≤ K * D t * (Y t)^2 := by
    have h := hn t (Ioo_subset_Icc_self ht)
    have hs := pow_le_pow_left₀ h (hdom t (Ioo_subset_Icc_self ht)) 2
    calc
      K * D t ^ 3 = K * D t * D t ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_nonneg hK h)
  have rr := reciprocal_of_driven_growth hab hK hε hcont (fun t ht => (hn t ht).trans (hdom t ht))
    hc hn hder growth
  rw [hYa] at rr
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  exact rr.trans (add_le_add (inv_anti₀ (add_pos_of_nonneg_of_pos (hn b hb) hε)
    (add_le_add (hdom b hb) le_rfl)) le_rfl)

/-- The integrated cubic inequality also gives a uniform bound. This version
only requires continuity of the enstrophy itself. -/
theorem enstrophy_bounded_of_integrated_cubic_budget {D : ℝ → ℝ} {a T K M : ℝ}
    (ha : a < T) (hK : 0 ≤ K) (hM : 0 ≤ M) (hsmall : K*M*D a < 1)
    (hc : ContinuousOn D (Ico a T)) (hn : ∀ t ∈ Ico a T, 0 ≤ D t)
    (hg : ∀ b ∈ Ico a T, D b ≤ D a + K * ∫ t in a..b, D t ^ 3)
    (hbudget : ∀ b ∈ Ico a T, (∫ t in a..b, D t) ≤ M) :
    ∃ B : ℝ, ∀ b ∈ Ico a T, D b ≤ B := by
  obtain ⟨ε,hε,hm⟩ := exists_reciprocal_margin hK hM (hn a ⟨le_rfl, ha⟩) hsmall
  refine ⟨((D a+ε)⁻¹ - K*M)⁻¹, ?_⟩
  intro b hb
  have sub : Icc a b ⊆ Ico a T := fun _ h => ⟨h.1, h.2.trans_lt hb.2⟩
  have rr := reciprocal_of_integrated_cubic hb.1 hK hε (hc.mono sub)
    (fun t ht => hn t (sub ht)) (fun t ht => hg t (sub ht))
  exact bound_of_reciprocal (hn b hb) hε hm (by linarith only [rr,mul_le_mul_of_nonneg_left (hbudget b hb) hK])

theorem calibrated_small_budget {ν : ℝ} (hν : 0 < ν)
    {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (r : SafeH1Restart restartParameter ν a u G) :
    27 / (32 * Real.pi ^ 4 * ν ^ 3) * (velocityEnergy (u r.time) / (2 * ν)) *
      gradientEnergy (G r.time) < 1 := by
  have hp : restartParameter ^ 6 = 16 / (27 * Real.pi ^ 4) := by
    unfold restartParameter
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hsmall := r.small_product
  rw [productThreshold, hp, div_div_eq_mul_div] at hsmall
  field_simp [Real.pi_pos.ne', hν.ne'] at hsmall ⊢
  nlinarith only [hsmall, mul_pos (pow_pos Real.pi_pos 4) (pow_pos hν 4)]

/-- The nonsharp Fourier splitting coefficient fits the calibrated native restart.
Consequently the finite dissipation budget alone bounds any continuous
enstrophy profile obeying this cubic estimate from that trace. -/
theorem calibrated_restart_enstrophy_bounded {ν T : ℝ} (hν : 0 < ν)
    {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (r : SafeH1Restart restartParameter ν a u G) (hrT : r.time < T)
    {D d : ℝ → ℝ} (htrace : D r.time = gradientEnergy (G r.time))
    (hc : ContinuousOn D (Ico r.time T)) (hn : ∀ t ∈ Ico r.time T, 0 ≤ D t)
    (hd : ∀ t ∈ Ioo r.time T, HasDerivAt D (d t) t)
    (hg : ∀ t ∈ Ioo r.time T, d t ≤ 27 / (32 * Real.pi ^ 4 * ν ^ 3) * D t ^ 3)
    (hbudget : ∀ b ∈ Ico r.time T, 2 * ν * (∫ t in r.time..b, D t) ≤ velocityEnergy (u r.time)) :
    ∃ B : ℝ, ∀ b ∈ Ico r.time T, D b ≤ B := by
  refine enstrophy_bounded_of_cubic_budget (M := velocityEnergy (u r.time) / (2 * ν)) hrT
    (by positivity) (div_nonneg (velocityEnergy_nonneg _) (by positivity))
    (htrace.symm ▸ calibrated_small_budget hν r) hc hn hd hg ?_
  intro b hb
  exact (le_div_iff₀ (by positivity : 0 < 2 * ν)).mpr (by simpa only [mul_comm (2 * ν)] using hbudget b hb)

/-- Integrated enstrophy growth with the exact selected trace and its
physical kinetic energy budget gives a uniform bound up to the endpoint. -/
theorem calibrated_restart_enstrophy_bounded_of_integral {ν T : ℝ} (hν : 0 < ν)
    {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (r : SafeH1Restart restartParameter ν a u G) (hrT : r.time < T)
    {D : ℝ → ℝ} (htrace : D r.time = gradientEnergy (G r.time))
    (hc : ContinuousOn D (Ico r.time T)) (hn : ∀ t ∈ Ico r.time T, 0 ≤ D t)
    (hg : ∀ b ∈ Ico r.time T, D b ≤ D r.time +
      (27 / (32 * Real.pi ^ 4 * ν ^ 3)) * ∫ t in r.time..b, D t ^ 3)
    (hbudget : ∀ b ∈ Ico r.time T, 2 * ν * (∫ t in r.time..b, D t) ≤ velocityEnergy (u r.time)) :
    ∃ B : ℝ, ∀ b ∈ Ico r.time T, D b ≤ B := by
  refine enstrophy_bounded_of_integrated_cubic_budget (M := velocityEnergy (u r.time) / (2 * ν)) hrT
    (by positivity) (div_nonneg (velocityEnergy_nonneg _) (by positivity))
    (htrace.symm ▸ calibrated_small_budget hν r) hc hn hg ?_
  intro b hb
  exact (le_div_iff₀ (by positivity : 0 < 2 * ν)).mpr (by simpa only [mul_comm (2 * ν)] using hbudget b hb)

end AttackOnStokes.QFAEquivalence3
