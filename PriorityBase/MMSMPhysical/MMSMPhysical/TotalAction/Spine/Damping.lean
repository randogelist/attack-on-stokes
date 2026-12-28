import MMSMPhysical.TotalAction.Spine.Dyadic

/-!
Derive the time-integrated premise in BX29 from differential inequalities
on finite classical strips. The proof never differentiates a square root.
-/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace MMSMPhysical.TotalAction.Dyadic

theorem damped {a b L M η : ℝ} {y dy : ℝ → ℝ}
    (hab : a < b) (hη : 0 ≤ η) (hM : 0 ≤ M) (h0 : y a ≤ M)
    (hc : ContinuousOn y (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt y (dy t) t)
    (he : ∀ t ∈ Ioo a b, dy t + L * y t ≤ L * (η * M)) :
    y b ≤ (Real.exp (-(L * (b - a))) + η) * M := by
  let f := fun t => Real.exp (L * (t - b)) * (y t - η * M)
  let df := fun t => Real.exp (L * (t - b)) * (dy t + L * y t - L * (η * M))
  have con : ContinuousOn f (Icc a b) := by
    exact (show Continuous (fun t : ℝ => Real.exp (L * (t - b))) by
      fun_prop).continuousOn.mul (hc.sub continuousOn_const)
  have diff (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt f (df t) t := by
    have hu : HasDerivAt (fun z : ℝ => L * (z - b)) L t := by
      simpa using (((hasDerivAt_id' t).sub_const b).const_mul L)
    have hv := hu.exp.mul ((hd t ht).sub_const (η * M))
    have hrate : df t =
        Real.exp (L * (t - b)) * L * (y t - η * M) +
          Real.exp (L * (t - b)) * dy t := by
      unfold df
      ring
    rw [hrate]
    exact hv
  obtain ⟨r, hr, hm⟩ := exists_hasDerivAt_eq_slope f df hab con diff
  have hn : df r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (Real.exp_pos _).le (sub_nonpos.mpr (he r hr))
  rw [hm, div_le_iff₀ (sub_pos.mpr hab), zero_mul] at hn
  have hh : f b ≤ f a := sub_nonpos.mp hn
  unfold f at hh
  rw [sub_self, mul_zero, Real.exp_zero, one_mul,
    show L * (a - b) = -(L * (b - a)) by ring] at hh
  have hu := mul_le_mul_of_nonneg_left
    ((sub_le_self (y a) (mul_nonneg hη hM)).trans h0)
    (Real.exp_pos (-(L * (b - a)))).le
  linarith only [hh, hu]

def damping (d j : ℕ) : ℝ :=
  ((↑(d - 1 + 2 : ℕ) : ℝ) * Real.log 2) / (delay (j + 1) - delay j)

theorem cooling_eq (d j : ℕ) (s : ℝ) :
    cooling d j s = damping d j * (s - delay j) := by
  unfold cooling damping
  simp only [div_eq_mul_inv]
  ring

/-- With s = 2^(d/2), ε = 1/(16 · 2^d · s). Each of the three
normalized transport terms fits one third of the forcing allowance. -/
theorem forcing_share (d : ℕ) (hd : 1 ≤ d) {s : ℝ} (hs : 1 ≤ s) :
    (1 + s) / (16 * (2 : ℝ) ^ d * s) ≤ ratio d / 2 / 3 := by
  rw [ratio_dyadic d hd]
  have hp : 0 < s := zero_lt_one.trans_le hs
  have he : ((2 : ℝ) ^ d)⁻¹ / 2 / 3 = 1 / (6 * (2 : ℝ) ^ d) := by
    field_simp <;> ring
  rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
  have ha : 6 * (1 + s) ≤ 16 * s := by linarith
  linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ (2 : ℝ) ^ d by positivity)]

/-- Scalar records measured on the time interval [0,1] after normalization.
The three nonlinear terms are separated from the orthogonal projection
and transport cancellations. Dissipation and pairings have been doubled. -/
structure Test (L η M y rate : ℝ) where
  diss : ℝ
  selfTerm : ℝ
  bandTerm : ℝ
  lowTerm : ℝ
  balance : rate + diss = selfTerm + bandTerm + lowTerm
  gradient : L * y ≤ diss
  selfBound : selfTerm ≤ L * (η * M) / 3
  bandBound : bandTerm ≤ L * (η * M) / 3
  lowBound : lowTerm ≤ L * (η * M) / 3

theorem Test.rate_le {L η M y rate : ℝ} (t : Test L η M y rate) :
    rate + L * y ≤ L * (η * M) := by
  linarith only [t.balance, t.gradient, t.selfBound, t.bandBound, t.lowBound]

structure Bands (d : ℕ) (E k R : ℝ) where
  hk : 0 ≤ k
  hR : 0 ≤ R
  high : ℕ → ℝ → ℝ
  rate : ℕ → ℝ → ℝ
  partialCharge : ℕ → ℝ
  base : ∀ s ∈ Icc (0 : ℝ) 1, high 0 s ≤ E
  nested : ∀ j, high (j+1) (delay j) ≤ high j (delay j)
  con : ∀ j, ContinuousOn (high (j+1)) (Icc (delay j) 1)
  diff : ∀ j t, t ∈ Ioo (delay j) 1 → HasDerivAt (high (j+1)) (rate (j+1) t) t
  test : ∀ j t, t ∈ Ioo (delay j) 1 →
    (∀ i ≤ j, high i t ≤ budget d E i) →
    Test (damping d j) (ratio d / 2) (budget d E j) (high (j+1) t) (rate (j+1) t)
  annuli : ∀ n, partialCharge n ≤ k ^ (d - 1) *
    (E + ∑ j ∈ Finset.range n, weight d ^ (j + 1) * high j 1)
  limit : Tendsto partialCharge atTop (𝓝 R)

theorem delay_mono : Monotone delay := by
  apply monotone_nat_of_le_succ
  intro j
  apply sub_nonneg.mp
  rw [delay_increment]
  positivity

def Bands.terminal {d : ℕ} {E k R : ℝ} (u : Bands d E k R) (hE : 0 ≤ E) :
    Terminal d E k R where
  hk := u.hk
  hR := u.hR
  high := u.high
  partialCharge := u.partialCharge
  base := u.base
  annuli := u.annuli
  limit := u.limit
  integrated := by
    intro j s hs hu hist
    have hlt : delay j < s := by
      refine lt_of_lt_of_le (sub_pos.mp ?_) hs
      rw [delay_increment]
      positivity
    have sub : Ioo (delay j) s ⊆ Ioo (delay j) 1 :=
      fun _ h => ⟨h.1, h.2.trans_le hu⟩
    rw [cooling_eq]
    refine damped (dy := u.rate (j+1)) hlt (half_pos (ratio_pos d)).le
      (budget_nonneg d hE j) ((u.nested j).trans (hist j le_rfl _ ⟨le_rfl, hlt.le⟩))
      ((u.con j).mono (fun _ h => ⟨h.1, h.2.trans hu⟩))
      (fun t ht => u.diff j t (sub ht)) ?_
    intro t ht
    exact (u.test j t (sub ht) fun i hi =>
      hist i hi t ⟨(delay_mono hi).trans ht.1.le, ht.2.le⟩).rate_le

end MMSMPhysical.TotalAction.Dyadic
end
