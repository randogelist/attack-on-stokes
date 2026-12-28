import MMSMPhysical.TotalAction.Spine.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
BX34–35. Read the actual lower integral on a global path as a real
primitive. Compare derivatives on compact positive intervals before
taking the upper endpoint to infinity. The cost limit uses the same
integer windows as r4 and requires their supremum to be finite.
-/
noncomputable section
open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace MMSMPhysical.TotalAction.Realize.Late

set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {ν t T C : ℝ} {R : ℝ → ℝ} {q : ℝ → ℝ≥0∞} {d : ℕ}

/-- The extension is used solely to invoke the two-sided real FTC. -/
def square (R : ℝ → ℝ) (x : ℝ) : ℝ := R (max x 0) ^ 2

theorem square_continuous (hc : ContinuousOn R (Ici 0)) :
    Continuous (square R) := by
  have hc' : Continuous (fun x : ℝ => R (max x 0)) :=
    hc.comp_continuous (show Continuous (fun x : ℝ => max x 0) by fun_prop)
      (fun x => show 0 ≤ max x 0 from le_max_right _ _)
  exact hc'.pow 2

def primitive (ν : ℝ) (R : ℝ → ℝ) (u : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..u, square R x) / ν ^ 3

theorem primitive_deriv (ν : ℝ) (hc : ContinuousOn R (Ici 0)) (x : ℝ) :
    HasDerivAt (primitive ν R) (square R x / ν ^ 3) x := by
  have h := square_continuous hc
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).div_const _

/-- Only the nonnegative-time values of q and R enter the identification. -/
theorem cost_read (hv : 0 < ν) (hc : ContinuousOn R (Ici 0))
    (hq : ∀ t, 0 ≤ t → q t = ENNReal.ofReal (R t ^ 2)) (ht : 0 ≤ t) :
    (cost ν ⊤ q t).toReal = primitive ν R t := by
  classical
  have hd : density ⊤ q t =
      (Ico 0 t).indicator (fun x => ENNReal.ofReal (square R x)) := by
    funext x
    unfold density
    by_cases h : x ∈ Ico 0 t
    · have hp : 0 ≤ x ∧ x < t ∧ ENNReal.ofReal x < ⊤ :=
        ⟨h.1, h.2, ENNReal.ofReal_lt_top⟩
      rw [if_pos hp, indicator_of_mem h, hq x h.1, square, max_eq_left h.1]
    · have hn : ¬ (0 ≤ x ∧ x < t ∧ ENNReal.ofReal x < ⊤) :=
        fun hx => h ⟨hx.1, hx.2.1⟩
      rw [if_neg hn, indicator_of_notMem h]
  have hi : (∫ x in Ico (0 : ℝ) t, square R x) =
      (∫⁻ x in Ico (0 : ℝ) t, ENNReal.ofReal (square R x)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => show 0 ≤ square R x from sq_nonneg _)
      (square_continuous hc).stronglyMeasurable.aestronglyMeasurable
  rw [cost, hd, lintegral_indicator measurableSet_Ico, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofReal hv.le,
    primitive, intervalIntegral.integral_of_le ht, ← integral_Ico_eq_integral_Ioc,
    hi, div_eq_mul_inv, mul_comm]

theorem cost_continuous (hv : 0 < ν) (hc : ContinuousOn R (Ici 0))
    (hq : ∀ t, 0 ≤ t → q t = ENNReal.ofReal (R t ^ 2)) :
    ContinuousOn (fun u => (cost ν ⊤ q u).toReal) (Ici 0) := by
  have h : Continuous (primitive ν R) :=
    continuous_iff_continuousAt.mpr fun x => (primitive_deriv ν hc x).continuousAt
  exact h.continuousOn.congr fun _ hx => cost_read hv hc hq hx

theorem cost_zero (hv : 0 < ν) (hc : ContinuousOn R (Ici 0))
    (hq : ∀ t, 0 ≤ t → q t = ENNReal.ofReal (R t ^ 2)) :
    (cost ν ⊤ q 0).toReal = 0 := by
  rw [cost_read hv hc hq le_rfl]
  simp [primitive]

theorem cost_deriv (hv : 0 < ν) (hc : ContinuousOn R (Ici 0))
    (hq : ∀ t, 0 ≤ t → q t = ENNReal.ofReal (R t ^ 2)) (ht : 0 < t) :
    HasDerivAt (fun u => (cost ν ⊤ q u).toReal) (R t ^ 2 / ν ^ 3) t := by
  have h := primitive_deriv ν hc t
  rw [show square R t = R t ^ 2 by rw [square, max_eq_left ht.le]] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with x hx
  exact cost_read hv hc hq hx.le

theorem cost_limit (hf : total (series ν ⊤ q) < ⊤) :
    Tendsto (fun u => (cost ν ⊤ q u).toReal) atTop
      (𝓝 (total (series ν ⊤ q)).toReal) := by
  have h : Tendsto (cost ν ⊤ q) atTop (𝓝 (total (series ν ⊤ q))) := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      unfold total at ha
      obtain ⟨n, hn⟩ := lt_iSup_iff.mp ha
      filter_upwards [eventually_ge_atTop (horizon n)] with x hx
      exact hn.trans_le (cost_mono ν ⊤ q hx)
    · intro b hb
      refine Eventually.of_forall fun x => ?_
      obtain ⟨n, hn⟩ := exists_nat_gt x
      have hh : x ≤ horizon n := hn.le.trans (Nat.cast_le.mpr (Nat.le_succ n))
      exact ((cost_mono ν ⊤ q hh).trans (window_le (series ν ⊤ q) n)).trans_lt hb
  exact (ENNReal.tendsto_toReal hf.ne).comp h

/-- A comparison on [T,x] followed by x → ∞. No differentiability at
the infinite endpoint is implicit in this statement. -/
theorem compare_remaining {F G dF dG : ℝ → ℝ} {A B : ℝ}
    (hF : ∀ x, T ≤ x → HasDerivAt F (dF x) x)
    (hG : ∀ x, T ≤ x → HasDerivAt G (dG x) x)
    (hf : Tendsto F atTop (𝓝 A)) (hg : Tendsto G atTop (𝓝 B))
    (h : ∀ x, T ≤ x → dF x ≤ dG x) :
    A - F T ≤ B - G T := by
  have hu : A - B ≤ F T - G T := by
    apply le_of_tendsto (hf.sub hg)
    filter_upwards [eventually_gt_atTop T] with x hx
    have hu (z : ℝ) (hz : T ≤ z) :
        HasDerivAt (fun r => F r - G r) (dF z - dG z) z :=
      (hF z hz).sub (hG z hz)
    obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope
      (fun r => F r - G r) (fun r => dF r - dG r) hx
      (fun y hy => (hu y hy.1).continuousAt.continuousWithinAt)
      (fun y hy => hu y hy.1.le)
    have hle : dF z - dG z ≤ 0 := sub_nonpos.mpr (h z hz.1.le)
    rw [he, div_le_iff₀ (sub_pos.mpr hx), zero_mul] at hle
    exact sub_nonpos.mp hle
  linarith only [hu]

/-- Comparison with the antiderivative −C x^(−m). The sign of C is free. -/
theorem power_upper {m A : ℝ} {F f : ℝ → ℝ} (hm : 0 < m) (ht : 0 < T)
    (hF : ∀ x, T ≤ x → HasDerivAt F (f x) x)
    (hf : Tendsto F atTop (𝓝 A))
    (h : ∀ x, T ≤ x → f x * x ^ (m + 1) / m ≤ C) :
    T ^ m * (A - F T) ≤ C := by
  let G := fun x : ℝ => -C * x ^ (-m)
  let g := fun x : ℝ => C * m / x ^ (m + 1)
  have hg (x : ℝ) (hx : T ≤ x) : HasDerivAt G (g x) x := by
    have hp := ht.trans_le hx
    have hd := (Real.hasDerivAt_rpow_const
      (x := x) (p := -m) (Or.inl hp.ne')).const_mul (-C)
    have he : g x = -C * (-m * x ^ (-m - 1)) := by
      unfold g
      rw [show -m - 1 = -(m + 1) by ring, Real.rpow_neg hp.le]
      ring
    rw [he]
    exact hd
  have hlim : Tendsto G atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hm).const_mul (-C)
  have hle (x : ℝ) (hx : T ≤ x) : f x ≤ g x :=
    (le_div_iff₀ (Real.rpow_pos_of_pos (ht.trans_le hx) (m + 1))).mpr
      ((div_le_iff₀ hm).mp (h x hx))
  have hc := compare_remaining hF hg hf hlim hle
  unfold G at hc
  rw [Real.rpow_neg ht.le, zero_sub, neg_mul, neg_neg, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos ht m)] at hc
  rw [mul_comm]
  exact hc

/-- Integral power comparison in (70). The coefficient C controls
R² t^(d−1), before division by viscosity or integration. -/
theorem tail_le (hd : 3 ≤ d) (hv : 0 < ν) (hc : ContinuousOn R (Ici 0))
    (hq : ∀ t, 0 ≤ t → q t = ENNReal.ofReal (R t ^ 2))
    (hf : total (series ν ⊤ q) < ⊤) (ht : 0 < T)
    (h : ∀ t, T ≤ t → R t ^ 2 * t ^ (d - 1) ≤ C) :
    (total (series ν ⊤ q)).toReal - (cost ν ⊤ q T).toReal ≤
      C / (((d - 2 : ℕ) : ℝ) * ν ^ 3 * T ^ (d - 2)) := by
  let m := ((d - 2 : ℕ) : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr (show 0 < d - 2 by omega)
  have ha (x : ℝ) (hx : T ≤ x) :
      R x ^ 2 / ν ^ 3 * x ^ (m + 1) / m ≤ C / (m * ν ^ 3) := by
    have he : m + 1 = ((d - 1 : ℕ) : ℝ) := by
      unfold m
      rw [← Nat.cast_add_one, show d - 2 + 1 = d - 1 by omega]
    rw [he, Real.rpow_natCast]
    calc
      _ = R x ^ 2 * x ^ (d - 1) / (m * ν ^ 3) := by field_simp <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (h x hx) (by positivity)
  have hu := power_upper (f := fun x => R x ^ 2 / ν ^ 3) hm ht
    (fun x hx => cost_deriv hv hc hq (ht.trans_le hx)) (cost_limit hf) ha
  calc
    _ ≤ C / (m * ν ^ 3) / T ^ m :=
      (le_div_iff₀ (Real.rpow_pos_of_pos ht m)).mpr ((mul_comm _ _).le.trans hu)
    _ = _ := by
      rw [show T ^ m = T ^ (d - 2) from Real.rpow_natCast T (d - 2)]
      change C / (m * ν ^ 3) / T ^ (d - 2) = C / (m * ν ^ 3 * T ^ (d - 2))
      field_simp <;> ring

/-! ### Two-pass Fourier splitting in BX35 -/

/-- A compact comparison starting at zero, requiring a two-sided
derivative of F only in the interior. -/
theorem compare_until {F G f g : ℝ → ℝ}
    (hc : ContinuousOn F (Ici 0)) (h0 : F 0 ≤ G 0)
    (hF : ∀ x, 0 < x → HasDerivAt F (f x) x)
    (hG : ∀ x, 0 ≤ x → HasDerivAt G (g x) x)
    (h : ∀ x, 0 < x → f x ≤ g x) (t : ℝ) (ht : 0 ≤ t) :
    F t ≤ G t := by
  rcases ht.eq_or_lt with he | hp
  · rw [← he]
    exact h0
  have cg : ContinuousOn G (Icc 0 t) :=
    fun x hx => (hG x hx.1).continuousAt.continuousWithinAt
  have cf : ContinuousOn F (Icc 0 t) := hc.mono fun _ hx => hx.1
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope
    (fun z => F z - G z) (fun z => f z - g z) hp (cf.sub cg)
    (fun z hz => (hF z hz.1).sub (hG z hz.1.le))
  have hd : f x - g x ≤ 0 := sub_nonpos.mpr (h x hx.1)
  rw [he, div_le_iff₀ (sub_pos.mpr hp), zero_mul] at hd
  exact sub_nonpos.mp ((sub_nonpos.mp hd).trans (sub_nonpos.mpr h0))

theorem shifted_pow (a x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun z : ℝ => (1 + z) ^ a) (a * (1+x) ^ (a-1)) x := by
  have hh : HasDerivAt (fun z : ℝ => 1 + z) 1 x :=
    (hasDerivAt_id' x).const_add 1
  simpa only [one_mul] using hh.rpow_const (p := a)
    (Or.inl (show (1+x : ℝ) ≠ 0 by positivity))

/-- The two inequalities correspond to splitting dissipation at radius
r² = (p+1)/(2ν(1+t)) and applying (75) on the low ball. H is the low
energy and I is the primitive of the kinetic energy. No time integral
bound, decay rate or limiting coefficient is a field. -/
structure Split (p E₀ M C : ℝ) (e : ℝ → ℝ) where
  de : ℝ → ℝ
  I : ℝ → ℝ
  H : ℝ → ℝ
  initial : e 0 = E₀
  energy : 0 ≤ E₀
  moment : 0 ≤ M
  scale : 0 ≤ C
  bound_initial : ∀ x, 0 ≤ x → e x ≤ E₀
  kinetic : ContinuousOn e (Ici 0)
  derivative : ∀ x, 0 < x → HasDerivAt e (de x) x
  prim_zero : I 0 = 0
  prim_nonneg : ∀ x, 0 ≤ x → 0 ≤ I x
  prim_cont : ContinuousOn I (Ici 0)
  prim_deriv : ∀ x, 0 < x → HasDerivAt I (e x) x
  dissipation : ∀ x, 0 < x → (1+x)*de x + (p+1)*e x ≤ (p+1)*H x
  low : ∀ x, 0 < x → (1+x)^p * H x ≤ C * (M + I x)^2

namespace Split

variable {p E₀ M : ℝ} {e : ℝ → ℝ}

theorem crude (s : Split p E₀ M C e) (x : ℝ) (hx : 0 ≤ x) :
    s.I x ≤ E₀ * x := by
  refine compare_until (G := fun t => E₀*t) (g := fun _ => E₀) (f := e)
    s.prim_cont (by rw [s.prim_zero, mul_zero]) s.prim_deriv ?_ ?_ x hx
  · intro y _
    simpa only [mul_one] using (hasDerivAt_id' y).const_mul E₀
  · exact fun y hy => s.bound_initial _ hy.le

theorem weighted (s : Split p E₀ M C e) (hp : 3 < p)
    {G g : ℝ → ℝ} (h0 : E₀ ≤ G 0)
    (hG : ∀ x, 0 ≤ x → HasDerivAt G (g x) x)
    (h : ∀ x, 0 < x → (p+1) * (C * (M+s.I x)^2) ≤ g x)
    (t : ℝ) (ht : 0 ≤ t) :
    e t * (1+t)^p * (1+t) ≤ G t := by
  let W := fun x : ℝ => (1+x)^(p+1) * e x
  let dW := fun x : ℝ => (1+x)^p * ((1+x)*s.de x + (p+1)*e x)
  have hc : ContinuousOn W (Ici 0) :=
    (show ContinuousOn (fun x : ℝ => (1+x)^(p+1)) (Ici 0) from
      fun x hx => (shifted_pow (p+1) x hx).continuousAt.continuousWithinAt).mul s.kinetic
  have hi : W 0 ≤ G 0 := by simpa [W, s.initial] using h0
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt W (dW x) x := by
    have hu := (shifted_pow (p+1) x hx.le).mul (s.derivative x hx)
    have he : dW x = ((p+1) * (1+x)^(p+1-1)) * e x + (1+x)^(p+1) * s.de x := by
      unfold dW
      rw [add_sub_cancel_right, Real.rpow_add_one (by positivity : 1+x ≠ 0)]
      ring
    rw [he]
    exact hu
  have hh (x : ℝ) (hx : 0 < x) : dW x ≤ g x := by
    unfold dW
    calc
      _ ≤ (1+x)^p * ((p+1)*s.H x) :=
        mul_le_mul_of_nonneg_left (s.dissipation x hx) (Real.rpow_nonneg (by positivity) _)
      _ = (p+1) * ((1+x)^p * s.H x) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (s.low x hx) (by linarith : 0 ≤ p+1)).trans
        (h x hx)
  have hu := compare_until hc hi hd hG hh t ht
  unfold W at hu
  rw [Real.rpow_add_one (by positivity : 1+t ≠ 0)] at hu
  calc
    _ = (1+t)^p * (1+t) * e t := by ring
    _ ≤ _ := hu

def firstConstant (p E₀ M C : ℝ) : ℝ := E₀ + (p+1) * C * (M+E₀)^2 / 3

theorem first_nonneg (s : Split p E₀ M C e) (hp : 3 < p) :
    0 ≤ firstConstant p E₀ M C := by
  have hE := s.energy
  have hC := s.scale
  have hP : 0 < p := by linarith
  unfold firstConstant
  positivity

theorem first (s : Split p E₀ M C e) (hp : 3 < p) (t : ℝ) (ht : 0 ≤ t) :
    e t ≤ firstConstant p E₀ M C * (1+t) ^ (2-p) := by
  let B := firstConstant p E₀ M C
  have hE := s.energy
  have hC := s.scale
  have hP : 0 < p := by linarith
  have hM := s.moment
  have h0 : E₀ ≤ B * (1 + (0 : ℝ)) ^ 3 := by
    simp only [add_zero, one_pow, mul_one]
    exact le_add_of_nonneg_right (by positivity : 0 ≤ (p+1)*C*(M+E₀)^2 / 3)
  have hd (x : ℝ) (_ : 0 ≤ x) :
      HasDerivAt (fun z : ℝ => B * (1+z)^3) (B * (3*(1+x)^2)) x := by
    have hi : HasDerivAt (fun z : ℝ => 1+z) 1 x := (hasDerivAt_id' x).const_add _
    simpa using! (hi.pow 3).const_mul B
  have hh (x : ℝ) (hx : 0 < x) :
      (p+1) * (C * (M+s.I x)^2) ≤ B * (3*(1+x)^2) := by
    have ha : M + s.I x ≤ (M+E₀) * (1+x) := by
      linarith only [s.crude x hx.le, hE, mul_nonneg hM hx.le]
    have hu := pow_le_pow_left₀ (add_nonneg hM (s.prim_nonneg x hx.le)) ha 2
    have hw := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (p+1)*C)
    unfold B firstConstant
    linarith only [hw, mul_nonneg hE (sq_nonneg (1+x))]
  have hw := s.weighted hp (G := fun x : ℝ => B*(1+x)^3)
    (g := fun x : ℝ => B*(3*(1+x)^2)) h0 hd hh t ht
  have ha : 0 < 1+t := by positivity
  rw [Real.rpow_sub ha, Real.rpow_two, ← mul_div_assoc,
    le_div_iff₀ (Real.rpow_pos_of_pos ha p)]
  exact (mul_le_mul_iff_left₀ ha).mp (by
    change e t * (1+t)^p * (1+t) ≤ B * (1+t)^2 * (1+t)
    rw [mul_assoc B, ← pow_succ]
    exact hw)

/-- The first exponent is integrable exactly for p > 3. -/
theorem primitive_bound (s : Split p E₀ M C e) (hp : 3 < p) (t : ℝ) (ht : 0 ≤ t) :
    s.I t ≤ firstConstant p E₀ M C / (p-3) := by
  let B := firstConstant p E₀ M C
  let D := B / (p-3)
  let G := fun x : ℝ => D - D * (1+x)^(3-p)
  have hD : 0 ≤ D := div_nonneg (s.first_nonneg hp) (sub_pos.mpr hp).le
  have h0 : s.I 0 ≤ G 0 := by simp [G, s.prim_zero]
  have hd (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt G (B * (1+x)^(2-p)) x := by
    have hh := ((shifted_pow (3-p) x hx).const_mul D).const_sub D
    have he : B * (1+x)^(2-p) = -(D * ((3-p) * (1+x)^(3-p-1))) := by
      unfold D
      have hne := (sub_pos.mpr hp).ne'
      rw [show (3 : ℝ)-p-1=2-p by ring]
      field_simp <;> ring
    rw [he]
    exact hh
  have h := compare_until (g := fun x : ℝ => B*(1+x)^(2-p))
    s.prim_cont h0 s.prim_deriv hd (fun x hx => s.first hp x hx.le) t ht
  exact h.trans (sub_le_self D (mul_nonneg hD (Real.rpow_nonneg (by positivity) _)))

/-- The second pass uses the same weighted identity with bounded I. -/
theorem bound (s : Split p E₀ M C e) (hp : 3 < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → e t * (1+t)^p ≤ B := by
  let D := firstConstant p E₀ M C / (p-3)
  let B := E₀ + (p+1) * (C * (M+D)^2)
  have hE := s.energy
  have hC := s.scale
  have hP : 0 < p := by linarith
  refine ⟨B, by unfold B; positivity, ?_⟩
  intro t ht
  have h0 : E₀ ≤ B * (1 + (0 : ℝ)) := by
    rw [add_zero, mul_one]
    exact le_add_of_nonneg_right (by positivity : 0 ≤ (p+1)*(C*(M+D)^2))
  have hd (x : ℝ) (_ : 0 ≤ x) :
      HasDerivAt (fun z : ℝ => B * (1+z)) B x := by
    have hi : HasDerivAt (fun z : ℝ => 1+z) 1 x := (hasDerivAt_id' x).const_add _
    simpa using! hi.const_mul B
  have hh (x : ℝ) (hx : 0 < x) :
      (p+1) * (C * (M+s.I x)^2) ≤ B := by
    have ha : M + s.I x ≤ M + D := add_le_add le_rfl (s.primitive_bound hp x hx.le)
    have hu := pow_le_pow_left₀ (add_nonneg s.moment (s.prim_nonneg x hx.le)) ha 2
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu hC) (by positivity : 0 ≤ p+1)).trans
      (le_add_of_nonneg_left hE)
  have hw := s.weighted hp (G := fun x : ℝ => B*(1+x)) (g := fun _ => B) h0 hd hh t ht
  exact (mul_le_mul_iff_left₀ (by positivity : 0 < 1+t)).mp hw

end Split
end MMSMPhysical.TotalAction.Realize.Late
end
