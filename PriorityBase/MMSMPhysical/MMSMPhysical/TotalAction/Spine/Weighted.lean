import MMSMPhysical.TotalAction.Spine.Prelude

/-!
Scalar core of BX24–BX26, (43)–(49).  The PDE supplies the Fourier
decomposition, the differentiable weighted energy and the integrated
pointwise multiplier bound in `Window`.  None of these declarations
asserts existence of that data for a particular native flow.
-/

noncomputable section

open Set
open scoped BigOperators

namespace MMSMPhysical.TotalAction.Weighted

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ### BX24. Cauchy–Schwarz on finite sets of frequency diagonals -/

/-- Each row `i` represents one diagonal of shell pairs, and `r i` its
geometric coefficient. Zero padding is allowed. -/
theorem mixed_finite {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a b : ι → κ → ℝ) (r : ι → ℝ) {U V K : ℝ}
    (hr : ∀ i ∈ s, 0 ≤ r i) (hK : ∑ i ∈ s, r i ≤ K)
    (ha : ∀ i ∈ s, ∑ j ∈ t, (a i j) ^ 2 ≤ U)
    (hb : ∀ i ∈ s, ∑ j ∈ t, (b i j) ^ 2 ≤ V) :
    (∑ i ∈ s, r i * ∑ j ∈ t, a i j * b i j) ≤ K * Real.sqrt U * Real.sqrt V := by
  calc
    _ ≤ ∑ i ∈ s, r i * (Real.sqrt U * Real.sqrt V) := by
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hr i hi)
      refine (Real.sum_mul_le_sqrt_mul_sqrt t (a i) (b i)).trans ?_
      exact mul_le_mul (Real.sqrt_le_sqrt (ha i hi)) (Real.sqrt_le_sqrt (hb i hi))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = (∑ i ∈ s, r i) * (Real.sqrt U * Real.sqrt V) := by rw [Finset.sum_mul]
    _ ≤ K * (Real.sqrt U * Real.sqrt V) := by
      exact mul_le_mul_of_nonneg_right hK (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by ring

/-- Scalar coefficient in (43), for `c ≥ 1`. -/
theorem mixed_coefficient {c K : ℝ} (hc : 1 ≤ c) (hK : 3 ≤ K) :
    2 + 1 / ((2 : ℝ) ^ c - 1) ≤ K := by
  have hp : (2 : ℝ) ≤ 2 ^ c := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hc
  have h : 1 / ((2 : ℝ) ^ c - 1) ≤ 1 := by
    apply (div_le_iff₀ (by linarith : 0 < (2 : ℝ) ^ c - 1)).mpr
    linarith
  linarith

/-! ### BX25. Weight optimization, scalar dissipation and first crossing -/

/-- Bernoulli's inequality at `z=(c−1)/(hx)` proves the sharp
pointwise estimate in (46) after division by viscosity.
Here `h = ν(T−t)` and `x = ω²`. -/
theorem weight_cost {c h x : ℝ} (hc : 1 < c) (hh : 0 < h) (hx : 0 < x) :
    c * h ^ (c - 1) / (c - 1) ^ (c - 1) ≤
      x ^ (1 - c) + h ^ c / (c - 1) ^ (c - 1) * x := by
  have hp : 0 < c - 1 := sub_pos.mpr hc
  have hz : 0 < (c - 1) / (h * x) := div_pos hp (mul_pos hh hx)
  have bern := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ (c - 1) / (h * x) - 1 by linarith) hc.le
  rw [show 1 + ((c - 1) / (h * x) - 1) = (c - 1) / (h * x) by ring,
      Real.div_rpow hp.le (mul_pos hh hx).le c, Real.mul_rpow hh.le hx.le] at bern
  have hpc : 0 < (c - 1) ^ c := Real.rpow_pos_of_pos hp _
  have hhc : 0 < h ^ c := Real.rpow_pos_of_pos hh _
  have hxc : 0 < x ^ c := Real.rpow_pos_of_pos hx _
  rw [Real.rpow_sub_one hh.ne' c, Real.rpow_sub_one hp.ne' c,
      Real.rpow_sub hx 1 c, Real.rpow_one]
  field_simp at bern ⊢
  linarith only [bern]

/-- On a compact interval a differentiable energy which cannot increase
below a barrier never rises above its initial value. We take the *first*
point reaching `min b (q T)`, so the derivative hypothesis is local. -/
theorem first_crossing {T b : ℝ} {q dq : ℝ → ℝ}
    (hT : 0 ≤ T) (hc : ContinuousOn q (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt q (dq t) t)
    (hi : q 0 < b) (hs : ∀ t ∈ Ioo 0 T, q t ≤ b → dq t ≤ 0) :
    q T ≤ q 0 := by
  by_contra! h
  let m := min b (q T)
  have hm : q 0 < m := lt_min hi h
  let S := Icc 0 T ∩ q ⁻¹' Ici m
  have hS : IsCompact S := by
    exact (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) (fun _ hx => hx.1)
  have hend : m ≤ q T := min_le_right b (q T)
  have hne : S.Nonempty := ⟨T, ⟨hT, le_rfl⟩, hend⟩
  obtain ⟨u, hu⟩ := hS.exists_isLeast hne
  have huT : u ≤ T := hu.1.1.2
  have hmu : m ≤ q u := hu.1.2
  have hu0 : 0 < u := by
    refine lt_of_le_of_ne hu.1.1.1 ?_
    intro he
    subst u
    exact hm.not_ge hmu
  have sub : Icc (0 : ℝ) u ⊆ Icc 0 T := fun _ hx => ⟨hx.1, hx.2.trans huT⟩
  have sub' : Ioo (0 : ℝ) u ⊆ Ioo 0 T := fun _ hx => ⟨hx.1, hx.2.trans_le huT⟩
  obtain ⟨x, hx, slope⟩ := exists_hasDerivAt_eq_slope q dq hu0
    (hc.mono sub) (fun t ht => hd t (sub' ht))
  have hxm : q x < m := by
    by_contra! hmx
    exact hx.2.not_ge (hu.2 ⟨sub ⟨hx.1.le, hx.2.le⟩, hmx⟩)
  have hpos : 0 < dq x := by
    rw [slope]
    exact div_pos (sub_pos.mpr (hm.trans_le hmu)) (sub_pos.mpr hu0)
  exact hpos.not_ge (hs x (sub' hx) (hxm.le.trans (min_le_left _ _)))

/-- `a` is the critical norm of v, `D` its dissipation,
`A` is the high-field dissipation divided by the weight parameter,
and `cost` is the contribution of the changing multiplier. -/
structure Balance (ν K Q rate : ℝ) where
  a : ℝ
  D : ℝ
  A : ℝ
  low : ℝ
  mixed : ℝ
  cost : ℝ
  control : a ^ 2 ≤ Q
  D_nonneg : 0 ≤ D
  A_nonneg : 0 ≤ A
  low_bound : |low| ≤ K * a * D
  mixed_bound : |mixed| ≤ K * a * A
  cost_bound : cost ≤ ν * (D + A)
  evolution : rate = 2 * (low + mixed - ν * (D + A)) + cost

theorem Balance.nonpos {ν K Q rate : ℝ} (w : Balance ν K Q rate)
    (hν : 0 < ν) (hK : 0 < K) (hQ : Q ≤ (ν / (2 * K)) ^ 2) :
    rate ≤ 0 := by
  have ha : w.a ≤ ν / (2 * K) := by
    have hpos : 0 < ν / (2 * K) := by positivity
    have hs := w.control.trans hQ
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (add_pos (hpos.trans h) hpos)]
  have hKa : K * w.a ≤ ν / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp ha
    nlinarith
  have hl := (le_abs_self w.low).trans
    (w.low_bound.trans (mul_le_mul_of_nonneg_right hKa w.D_nonneg))
  have hm := (le_abs_self w.mixed).trans
    (w.mixed_bound.trans (mul_le_mul_of_nonneg_right hKa w.A_nonneg))
  rw [w.evolution]
  linarith only [hl, hm, w.cost_bound]

/-! ### BX26. Terminal energy and action majorant -/

def g (c : ℝ) : ℝ := (c - 1) ^ (c - 1)

/-- The sufficient time in (42), writing κν² as (ν/(2K))². -/
def cutoff (ν K c E : ℝ) : ℝ :=
  ((g c * E / (ν / (2 * K)) ^ 2) ^ c⁻¹) / ν

def majorant (ν c E T : ℝ) : ℝ :=
  g c * E / (ν * T) ^ c

theorem cutoff_iff {ν K c E T : ℝ} (hν : 0 < ν) (hK : 0 < K)
    (hc : 1 < c) (hE : 0 ≤ E) (hT : 0 < T) :
    cutoff ν K c E ≤ T ↔ majorant ν c E T ≤ (ν / (2 * K)) ^ 2 := by
  have hp : 0 < c := by linarith
  have hg : 0 < g c := Real.rpow_pos_of_pos (sub_pos.mpr hc) (c - 1)
  have hb : 0 < (ν / (2 * K)) ^ 2 := by positivity
  have ha := div_nonneg (mul_nonneg hg.le hE) hb.le
  have ht := mul_pos hν hT
  unfold cutoff majorant
  rw [div_le_iff₀ hν, mul_comm T ν, ← Real.rpow_le_rpow_iff
    (Real.rpow_nonneg ha c⁻¹) ht.le hp, Real.rpow_inv_rpow ha hp.ne',
    div_le_iff₀ hb, div_le_iff₀ (Real.rpow_pos_of_pos ht c),
    mul_comm ((ν * T) ^ c) ((ν / (2 * K)) ^ 2)]

/-- Data of the scalar identities on one strictly active window.
`B` denotes the explicit initial spectral majorant in (48). -/
structure Window (ν K T C B : ℝ) where
  q : ℝ → ℝ
  dq : ℝ → ℝ
  continuous : ContinuousOn q (Icc 0 T)
  differentiable : ∀ t ∈ Ioo 0 T, HasDerivAt q (dq t) t
  initial : q 0 < B ∨ (q 0 = 0 ∧ B = 0)
  terminal : q T = C
  balance : ∀ t ∈ Ioo 0 T, Balance ν K (q t) (dq t)

theorem Window.entry {ν K T C B : ℝ} (W : Window ν K T C B)
    (hν : 0 < ν) (hK : 0 < K) (hT : 0 < T)
    (hB : B ≤ (ν / (2 * K)) ^ 2) : C ≤ B := by
  have hi : W.q 0 < (ν / (2 * K)) ^ 2 ∧ W.q 0 ≤ B := by
    rcases W.initial with hi | ⟨hi, hzero⟩
    · exact ⟨hi.trans_le hB, hi.le⟩
    · rw [hi, hzero]
      exact ⟨by positivity, le_rfl⟩
  rw [← W.terminal]
  exact (first_crossing hT.le W.continuous W.differentiable hi.1
    (fun t ht hq => (W.balance t ht).nonpos hν hK hq)).trans hi.2

/-- Substitution of the terminal bound into the small-data tail inequality. -/
theorem Window.tail {ν K T C B J : ℝ} (W : Window ν K T C B)
    (hν : 0 < ν) (hK : 0 < K) (hT : 0 < T)
    (hB : B ≤ (ν / (2 * K)) ^ 2) (hC : 0 ≤ C)
    (small : C ≤ (ν / (2 * K)) ^ 2 → J ≤ C ^ 2 / (2 * ν ^ 4)) :
    J ≤ B ^ 2 / (2 * ν ^ 4) := by
  have h := W.entry hν hK hT hB
  have hs : C ^ 2 ≤ B ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg (hC.trans h) hC)]
  exact (small (h.trans hB)).trans (div_le_div_of_nonneg_right hs (by positivity))

end MMSMPhysical.TotalAction.Weighted
end
