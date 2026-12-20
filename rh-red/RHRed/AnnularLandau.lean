import RHRed.RadialCalibration

/-!
# An annular Landau criterion

Delay by log 16 in the logarithmic variable. The multiplier is positive
on the real interval of interest and nonzero everywhere in the open strip.
The opposite sign of the second prime kernel costs a transition interval,
estimated below using all its integers.

The signed prime formula, polar transform, Landau theorem and quadratic twist
selection are from the compact project by Levent Alpöge with Claude.
The last step follows RHCriterion's principal-character and reflection proof.
The final implication leaves the arithmetic Growth estimate explicit.
-/

set_option autoImplicit false

namespace RHRed.AnnularLandau
open Set Filter MeasureTheory Topology RHRed.RadialDescent

noncomputable section

def delay (h : ℝ) (F : ℝ → ℝ) : ℝ → ℝ :=
  (Ioi h).indicator (fun v => F (v-h))

def multiplier (h : ℝ) (s : ℂ) : ℂ := Complex.exp ((1-s) * h) - 1

private theorem analytic_multiplier (h : ℝ) (s : ℂ) : AnalyticAt ℂ (multiplier h) s := by
  unfold multiplier
  fun_prop

private theorem shift_integral (F : ℝ → ℝ) {h : ℝ} (hh : 0 ≤ h) (s : ℂ) :
    (∫ v : ℝ in Ioi 0, (delay h F v : ℂ) * Complex.exp ((1-s)*v)) =
    Complex.exp ((1-s)*h) * ∫ v : ℝ in Ioi 0, (F v : ℂ) * Complex.exp ((1-s)*v) := by
  let f (v : ℝ) := (F v : ℂ) * Complex.exp ((1-s)*v)
  change _ = Complex.exp ((1-s)*h) * ∫ v in Ioi (0 : ℝ), f v
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_sub_right_eq_self ((Ioi (0 : ℝ)).indicator f) h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : h < v
  · have h0 : v ∈ Ioi (0 : ℝ) := hh.trans_lt hv
    have hu : v-h ∈ Ioi (0 : ℝ) := sub_pos.mpr hv
    have ht : (1-s) * (h : ℂ) + (1-s) * ((v-h : ℝ) : ℂ) = (1-s) * v := by
      rw [Complex.ofReal_sub]
      ring
    rw [Set.indicator_of_mem h0, Set.indicator_of_mem hu, delay,
      Set.indicator_of_mem (show v ∈ Ioi h from hv)]
    change (F (v-h) : ℂ) * Complex.exp ((1-s)*v) =
      Complex.exp ((1-s)*h) * ((F (v-h) : ℂ) * Complex.exp ((1-s)*((v-h : ℝ) : ℂ)))
    rw [mul_left_comm (Complex.exp ((1-s)*h)) (F (v-h) : ℂ),
      ← Complex.exp_add, ht]
  · have hu : v-h ∉ Ioi (0 : ℝ) := not_lt.mpr (sub_nonpos.mpr (le_of_not_gt hv))
    rw [Set.indicator_of_notMem hu, mul_zero]
    by_cases h0 : v ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem h0, delay, Set.indicator_of_notMem
        (show v ∉ Ioi h from hv), Complex.ofReal_zero, zero_mul]
    · exact Set.indicator_of_notMem h0 _

/-- The lower cutoff in delay eliminates any boundary correction. -/
theorem polar_difference {F : ℝ → ℝ} {r : ℂ → ℂ} (H : IsPolar F r)
    {h : ℝ} (hh : 0 ≤ h) :
    IsPolar (fun v => delay h F v - F v) (fun s => multiplier h s * r s) := by
  obtain ⟨hm, C, Φ, hΦ, hC, hi, ha, hr⟩ := H
  have hm' : Measurable (delay h F) := by
    unfold delay
    refine Measurable.indicator ?_ measurableSet_Ioi
    exact hm.comp (show Measurable (fun v : ℝ => v - h) by fun_prop)
  have hC0 : 0 ≤ C := by
    have hz := (abs_nonneg _).trans (hC 0 le_rfl)
    simpa using hz
  have hD (v : ℝ) (_ : 0 ≤ v) : |delay h F v| ≤ C * Real.exp v := by
    by_cases hv : h < v
    · rw [delay, Set.indicator_of_mem (show v ∈ Ioi h from hv)]
      exact (hC _ (sub_nonneg.mpr hv.le)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_self v hh)) hC0)
    · rw [delay, Set.indicator_of_notMem (show v ∉ Ioi h from hv), abs_zero]
      exact mul_nonneg hC0 (Real.exp_pos _).le
  refine ⟨hm'.sub hm, C+C, fun s => multiplier h s * Φ s, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun s => (analytic_multiplier h s).meromorphicAt.mul (hΦ s)
  · intro v hv
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add (hD v hv) (hC v hv))
  · intro s hs
    have i := integrableOn_laplace_of_abs_le hm hC hs
    have j := integrableOn_laplace_of_abs_le hm' hD hs
    have hsplit (v : ℝ) :
        ((delay h F v - F v : ℝ) : ℂ) * Complex.exp ((1-s)*v) =
        (delay h F v : ℂ) * Complex.exp ((1-s)*v) -
        (F v : ℂ) * Complex.exp ((1-s)*v) := by
      rw [Complex.ofReal_sub, sub_mul]
    simp only [hsplit]
    rw [integral_sub j i, shift_integral F hh s, hi s hs, multiplier, sub_mul, one_mul]
  · intro s hs
    have he : (fun z : ℂ => (z-1) * (multiplier h z * Φ z)) =
        (fun z => multiplier h z * ((z-1) * Φ z)) := by
      funext z
      ring
    rw [he]
    exact (analytic_multiplier h s).mul (ha s hs)
  · intro ρ hρ
    have he : (fun z : ℂ => (z-ρ) * (multiplier h z * Φ z)) =
        (fun z => multiplier h z * ((z-ρ) * Φ z)) := by
      funext z
      ring
    rw [he]
    have ht : Tendsto (multiplier h) (𝓝[≠] ρ) (𝓝 (multiplier h ρ)) :=
      tendsto_inf_left (analytic_multiplier h ρ).continuousAt
    exact ht.mul (hr ρ hρ)

theorem multiplier_ne_zero {h : ℝ} (hh : 0 < h) {ρ : ℂ} (hu : ρ.re < 1) :
    multiplier h ρ ≠ 0 := by
  have hp : 0 < ((1-ρ) * (h : ℂ)).re := by
    rw [Complex.re_mul_ofReal, Complex.sub_re, Complex.one_re]
    exact mul_pos (sub_pos.mpr hu) hh
  intro hz
  have he : Complex.exp ((1-ρ) * h) = 1 := sub_eq_zero.mp hz
  have hn : ‖Complex.exp ((1-ρ) * h)‖ = ‖(1 : ℂ)‖ :=
    congrArg (fun z : ℂ => ‖z‖) he
  rw [Complex.norm_exp, norm_one] at hn
  exact (Real.one_lt_exp_iff.mpr hp).ne' hn

/-- On the real line above β the residues are nonnegative up to 1 and
vanish from 1 onwards. The annular upper bound alone then suffices. -/
theorem residue_zero {F : ℝ → ℝ} {r : ℂ → ℂ} (H : IsPolar F r)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (hs : ∀ x : ℝ, β < x → x < 1 → 0 ≤ (r x).re)
    (hz : ∀ x : ℝ, 1 ≤ x → r x = 0)
    (hb : ∀ᶠ v : ℝ in atTop, F (v-h) - F v ≤ Real.exp ((β-1)*v))
    {ρ : ℂ} (hl : β < ρ.re) (hu : ρ.re < 1) : r ρ = 0 := by
  have he : ∀ᶠ v : ℝ in atTop, delay h F v - F v ≤ Real.exp ((β-1)*v) := by
    filter_upwards [hb, eventually_gt_atTop h] with v hv hhv
    rwa [delay, Set.indicator_of_mem (show v ∈ Ioi h from hhv)]
  have hs' (x : ℝ) (hx : β < x) : 0 ≤ (multiplier h x * r x).re := by
    rcases lt_or_ge x 1 with hu' | hu'
    · have hmul : multiplier h x = ((Real.exp ((1-x)*h)-1 : ℝ) : ℂ) := by
        simp [multiplier, Complex.ofReal_exp]
      rw [hmul, Complex.re_ofReal_mul]
      exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr
        (mul_nonneg (sub_nonneg.mpr hu'.le) hh.le))) (hs x hx hu')
    · simp [hz x hu']
  have hr := (polar_difference H hh.le).landau hβ hs' he hl
  exact (mul_eq_zero.mp hr).resolve_left (multiplier_ne_zero hh hu)

/- The finite sum is the one in New.Endgame.PrimeError. The upper hinge
argument uses the reciprocal interpolation weights of RHRed.RadialShell. -/

open ArithmeticFunction DirichletCharacter Nat ArithmeticFunction.vonMangoldt in
private theorem chord_lambda_le (d : Nat.Primes) (k : ℕ) :
    lambdaClass d.1 18480 k ≤ 2 * Real.log (k : ℝ) := by
  have hn := vonMangoldt_nonneg (n := k)
  have hl := vonMangoldt_le_log (n := k)
  have hz := hn.trans hl
  simp [lambdaClass, chiK, Set.indicator, quadraticCharFun, sub_ite]
  grind

private def chordMass (d : Nat.Primes) (N : ℕ) (z : ℝ) :=
  ∑ k ∈ Finset.Icc 1 N,
    lambdaClass d.1 18480 k * ((N : ℝ) / k - (N : ℝ) / z)⁺ / (N : ℝ)

private theorem chord_mass_upper (d : Nat.Primes) (N : ℕ) {a x b l r : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hs : l+r = 1)
    (hm : l*((N : ℝ)/a) + r*((N : ℝ)/b) = (N : ℝ)/x) :
    chordMass d N x ≤ l * chordMass d N a + r * chordMass d N b := by
  unfold chordMass
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  let c := (N : ℝ) / k
  have h : (c - N/x)⁺ ≤ l * (c - N/a)⁺ + r * (c - N/b)⁺ := by
    simp only [posPart_def]
    apply sup_le
    · calc
        c - N/x = l * (c - N/a) + r * (c - N/b) := by
          rw [← hm]
          linear_combination (-c) * hs
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left le_sup_left hl)
          (mul_le_mul_of_nonneg_left le_sup_left hr)
    · exact add_nonneg (mul_nonneg hl le_sup_right) (mul_nonneg hr le_sup_right)
  have hw := (lambdaClass_nonneg_and_abs_le d.1 18480 k).1
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hw)
    (Nat.cast_nonneg N)).trans_eq ?_
  unfold c
  ring

/-- Only indices crossing the larger cutoff can give a loss. -/
private theorem chord_mass_lower (d : Nat.Primes) (J N : ℕ) {a x b l r : ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) (hJ : (J : ℝ) = a) (hN : (N : ℝ) = b)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hs : l+r = 1)
    (hm : l*((N : ℝ)/a) + r*((N : ℝ)/b) = (N : ℝ)/x) :
    l * chordMass d N a + r * chordMass d N b ≤ chordMass d N x +
      (b-a) * (2 * Real.log b * (b/a - b/b) / b) := by
  have hab := hax.trans hxb
  have hJN : J ≤ N := Nat.cast_le.mp (hJ.le.trans (hab.trans hN.ge))
  let C := 2 * Real.log b * ((N : ℝ)/a - (N : ℝ)/b) / (N : ℝ)
  have hcost : (∑ k ∈ Finset.Icc 1 N, if J < k then C else 0) =
      (b-a) * (2 * Real.log b * (b/a - b/b) / b) := by
    have hfilter : (Finset.Icc 1 N).filter (fun k => J < k) = Finset.Ioc J N := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
      Nat.cast_sub hJN, hN, hJ]
    unfold C
    rw [hN]
  rw [← hcost]
  unfold chordMass
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
  have hk0 : 0 < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hnn : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  let c := (N : ℝ) / k
  let w := lambdaClass d.1 18480 k
  have hw : 0 ≤ w := (lambdaClass_nonneg_and_abs_le d.1 18480 k).1
  change l * (w * (c - N/a)⁺ / N) + r * (w * (c - N/b)⁺ / N) ≤
    w * (c - N/x)⁺ / N + (if J < k then C else 0)
  by_cases hj : J < k
  · rw [if_pos hj]
    have hka : a ≤ (k : ℝ) := hJ.ge.trans (Nat.cast_le.mpr hj.le)
    have hkb : (k : ℝ) ≤ b := (Nat.cast_le.mpr hkN).trans hN.le
    have hw' : w ≤ 2 * Real.log b := (chord_lambda_le d k).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log hk0 hkb) (by norm_num))
    have cap (z : ℝ) (hz : 0 < z) (hzb : z ≤ b) : w * (c - N/z)⁺ / N ≤ C := by
      have ht : (c - N/z)⁺ ≤ (N : ℝ)/a - (N : ℝ)/b := by
        rw [posPart_def]
        exact sup_le (sub_le_sub (div_le_div_of_nonneg_left hnn ha hka)
          (div_le_div_of_nonneg_left hnn hz hzb))
          (sub_nonneg.mpr (div_le_div_of_nonneg_left hnn ha hab))
      have ht0 : 0 ≤ (c - N/z)⁺ := by rw [posPart_def]; exact le_sup_right
      exact div_le_div_of_nonneg_right (mul_le_mul hw' ht ht0 (hw.trans hw')) hnn
    have hz : 0 ≤ (c - N/x)⁺ := by rw [posPart_def]; exact le_sup_right
    calc
      _ ≤ l*C + r*C := add_le_add (mul_le_mul_of_nonneg_left (cap a ha hab) hl)
        (mul_le_mul_of_nonneg_left (cap b (ha.trans_le hab) le_rfl) hr)
      _ = C := by rw [← add_mul, hs, one_mul]
      _ ≤ _ := le_add_of_nonneg_left (div_nonneg (mul_nonneg hw hz) hnn)
  · rw [if_neg hj, add_zero]
    have hka : (k : ℝ) ≤ a := (Nat.cast_le.mpr (le_of_not_gt hj)).trans hJ.le
    have ht (z : ℝ) (haz : a ≤ z) : (c - N/z)⁺ = c - N/z := by
      rw [posPart_def]
      exact sup_eq_left.mpr (sub_nonneg.mpr (div_le_div_of_nonneg_left hnn hk0
        (hka.trans haz)))
    rw [ht a le_rfl, ht b hab, ht x hax]
    have he : l*(c - N/a) + r*(c - N/b) = c - N/x := by
      rw [← hm]
      linear_combination c * hs
    apply le_of_eq
    rw [← he]
    ring

private theorem chord_error (d : Nat.Primes) (N : ℕ) {z : ℝ} (hz : 0 < z)
    (hu : 16*z ≤ N) :
    err d z - err d (16*z) =
      chordMass d N z - chordMass d N (16*z) + Real.log 16 / (Nat.totient 18480 : ℝ) := by
  have h : z ≤ N := by linarith only [hu, hz]
  unfold err chordMass
  rw [primeError_eq_sum (d := d.1) (M := 18480) N hz h,
    primeError_eq_sum (d := d.1) (M := 18480) N (by positivity : 0 < 16*z) hu,
    Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) hz.ne']
  ring

private theorem chord_cost {t a b : ℝ} (ht : 1 ≤ t) (ha : a = t^4)
    (hb : b = (t+1)^4) (hab : a ≤ b) :
    (16*b-16*a) * (2 * Real.log (16*b) * (16*b/(16*a) - 16*b/(16*b)) / (16*b)) ≤
      450 * Real.log (16*b) / t^2 := by
  have ht0 := zero_lt_one.trans_le ht
  have ha1 : 1 ≤ a := by rw [ha]; exact one_le_pow₀ ht
  have ha0 := zero_lt_one.trans_le ha1
  have hb0 := ha0.trans_le hab
  have hlog := Real.log_nonneg (show 1 ≤ 16*b by linarith only [ha1, hab])
  have ht2 : t ≤ t^2 := by nlinarith
  have ht3 : t^2 ≤ t^3 := by nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg t)]
  have step : b - a ≤ 15*t^3 := by rw [ha, hb]; linarith only [ht, ht2, ht3]
  have sqstep := pow_le_pow_left₀ (sub_nonneg.mpr hab) step 2
  have hden := mul_le_mul_of_nonneg_left hab ha0.le
  calc
    _ = 2 * Real.log (16*b) * ((b-a)^2/(a*b)) := by field_simp <;> ring
    _ ≤ 2 * Real.log (16*b) * ((15*t^3)^2/(a*a)) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div₀ (sq_nonneg _) sqstep (by positivity : 0 < a*a) hden) (by positivity)
    _ = _ := by rw [ha]; field_simp <;> ring

/-- Interpolation for the signed increment in the reciprocal radial coordinate.
The only loss is paid on (16*n^4,16*(n+1)^4], with every prime power included. -/
theorem annular_chord (d : Nat.Primes) (n : ℕ) (hn : 1 ≤ n) {x : ℝ}
    (hl : cutoff n ≤ x) (hu : x ≤ cutoff (n+1)) :
    err d x - err d (16*x) ≤
      max (err d (cutoff n) - err d (cutoff (2*n)))
        (err d (cutoff (n+1)) - err d (cutoff (2*(n+1)))) +
      450 * Real.log (16 * cutoff (n+1)) / (n:ℝ)^2 := by
  let a := cutoff n
  let b := cutoff (n+1)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  have hb' : b = ((n:ℝ)+1)^4 := by simp [b, cutoff]
  have ha : 0 < a := pow_pos hn0 4
  have hab : a < b := by
    rw [hb']
    exact pow_lt_pow_left₀ (lt_add_one (n:ℝ)) hn0.le (by decide : (4:ℕ) ≠ 0)
  have hax : a ≤ x := hl
  have hxb : x ≤ b := hu
  have hx := ha.trans_le hax
  have hb := hx.trans_le hxb
  have hd := sub_pos.mpr hab
  let l := a*(b-x)/(x*(b-a))
  let r := b*(x-a)/(x*(b-a))
  have hl' : 0 ≤ l := div_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hxb)) (by positivity)
  have hr' : 0 ≤ r := div_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hax)) (by positivity)
  have hs : l+r = 1 := by unfold l r; field_simp <;> ring
  let J := 16*n^4
  let N := 16*(n+1)^4
  have hJ : (J : ℝ) = 16*a := by simp [J, a, cutoff]
  have hN : (N : ℝ) = 16*b := by simp [N, b, cutoff]
  have hm : l*((N : ℝ)/a) + r*((N : ℝ)/b) = (N : ℝ)/x := by
    unfold l r
    field_simp <;> ring
  have hm' : l*((N : ℝ)/(16*a)) + r*((N : ℝ)/(16*b)) = (N : ℝ)/(16*x) := by
    unfold l r
    field_simp <;> ring
  have up := chord_mass_upper d N hl' hr' hs hm
  have low := chord_mass_lower d J N (by positivity : 0 < 16*a)
    (by linarith only [hax] : 16*a ≤ 16*x) (by linarith only [hxb] : 16*x ≤ 16*b)
    hJ hN hl' hr' hs hm'
  have cost := chord_cost (a := a) (b := b) hn1 rfl hb' hab.le
  have hbound : err d x - err d (16*x) ≤
      l*(err d a - err d (16*a)) + r*(err d b - err d (16*b)) +
      450 * Real.log (16*b) / (n:ℝ)^2 := by
    rw [chord_error d N hx (by linarith only [hN,hxb]),
      chord_error d N ha (by linarith only [hN,hab]), chord_error d N hb hN.ge]
    linear_combination up + low + cost - (Real.log 16 / (Nat.totient 18480 : ℝ)) * hs
  have double (j : ℕ) : cutoff (2*j) = 16 * cutoff j := by
    unfold cutoff
    push_cast
    ring
  rw [double n, double (n+1)]
  refine hbound.trans (add_le_add ?_ le_rfl)
  let B := max (err d a - err d (16*a)) (err d b - err d (16*b))
  calc
    _ ≤ l*B + r*B := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hl')
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hr')
    _ = B := by rw [← add_mul, hs, one_mul]

/-- Bracket a real argument by adjacent fourth powers above a specified index. -/
private theorem bracket_fourth {N : ℕ} {x : ℝ} (hx : cutoff N ≤ x) :
    ∃ n : ℕ, N ≤ n ∧ cutoff n ≤ x ∧ x ≤ cutoff (n+1) := by
  let t := Real.sqrt (Real.sqrt x)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hx0 : 0 ≤ x := (pow_nonneg (Nat.cast_nonneg N) 4).trans hx
  have ht4 : t^4 = x := by
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul]
    unfold t
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx0]
  have low : (N : ℝ) ≤ t := by
    by_contra! h
    have h4 : t^4 < (N : ℝ)^4 := pow_lt_pow_left₀ h ht (by decide)
    exact (not_lt_of_ge hx) (ht4.symm.trans_lt h4)
  refine ⟨⌊t⌋₊, Nat.le_floor low, ?_, ?_⟩
  · exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le ht) 4).trans_eq ht4
  · unfold cutoff
    rw [Nat.cast_add, Nat.cast_one, ← ht4]
    exact pow_le_pow_left₀ ht (Nat.lt_floor_add_one t).le 4

private theorem scale_allowance {y ε : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hp : 0 < 4*ε) (hl : cutoff m ≤ y) (hu : y ≤ 256 * cutoff m) :
    Real.sqrt y * allowance (ε/2) m ≤ y ^ (4*ε) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hc : 0 < cutoff m := pow_pos hm' 4
  have hs : Real.sqrt y ≤ 16 * Real.sqrt (cutoff m) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hc.le]
    exact hu.trans_eq (by ring)
  have hr := Real.rpow_le_rpow hc.le hl hp.le
  unfold allowance
  calc
    _ ≤ 16 * Real.sqrt (cutoff m) * (cutoff m ^ rate (ε/2) / 32) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = cutoff m ^ (4*ε) / 2 := by
      rw [Real.sqrt_eq_rpow, show 4*ε = (1:ℝ)/2 + rate (ε/2) by unfold rate; ring,
        Real.rpow_add hc]
      ring
    _ ≤ _ := (div_le_self (Real.rpow_nonneg hc.le _) (by norm_num : (1:ℝ) ≤ 2)).trans hr

/-- After normalization by √y the only cost of the transition strip is logarithmic. -/
private theorem scale_transition {y ε : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hp : 0 < 4*ε) (hy : 16 ≤ y) (hl : cutoff (n+1) ≤ y)
    (hu : y ≤ 256 * cutoff n) :
    Real.sqrt y * (450 * Real.log (16 * cutoff (n+1)) / (n:ℝ)^2) ≤
      (14400 / (4*ε)) * y ^ (4*ε) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hy0 : 0 < y := by linarith only [hy]
  have h1 : (1:ℝ) ≤ n+1 := by linarith only [hn']
  have hb : 1 ≤ cutoff (n+1) := by
    unfold cutoff
    rw [Nat.cast_add, Nat.cast_one]
    exact one_le_pow₀ h1
  have h16 : 1 ≤ 16 * cutoff (n+1) := by linarith only [hb]
  have hs : Real.sqrt y ≤ 16 * (n:ℝ)^2 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, hu.trans_eq (by unfold cutoff; ring)⟩
  have hl' : Real.log (16 * cutoff (n+1)) ≤ 2 * Real.log y := by
    have hprod := mul_le_mul hy hl (zero_le_one.trans hb) hy0.le
    exact (Real.log_le_log (zero_lt_one.trans_le h16) hprod).trans_eq
      (by rw [Real.log_mul hy0.ne' hy0.ne']; ring)
  have hlog : Real.log y ≤ y ^ (4*ε) / (4*ε) := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm, ← Real.log_rpow hy0]
    exact Real.log_le_self (Real.rpow_nonneg hy0.le _)
  have hnn := Real.log_nonneg h16
  calc
    _ ≤ (16 * (n:ℝ)^2) * (450 * Real.log (16 * cutoff (n+1)) / (n:ℝ)^2) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = 7200 * Real.log (16 * cutoff (n+1)) := by field_simp <;> ring
    _ ≤ 14400 * (y ^ (4*ε) / (4*ε)) := by linarith only [hl', hlog]
    _ = _ := by ring

/-- The estimate at ε/2 absorbs the logarithm and all fixed scale factors. -/
theorem annular_eventually (ha : Annuli) (d : Nat.Primes) (hd : (d.1 : ZMod 18480) = 9239)
    (ε : ℝ) (hε : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ v : ℝ in atTop, err d (Real.exp (v - Real.log 16)) - err d (Real.exp v) ≤
      Real.exp ((8 * ε + (2 : ℝ)⁻¹ - 1) * v) := by
  have hp : 0 < 4*ε := by linarith only [hε.1]
  have he : 0 < (ε/2) / 6 ∧ ε/2 < 1/100 := by constructor <;> linarith [hε.1, hε.2]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha d hd (ε/2) he)
  suffices hh : ∀ᶠ y : ℝ in atTop, err d (y/16) - err d y ≤ y ^ rate ε by
    filter_upwards [Real.tendsto_exp_atTop.eventually hh] with v hv
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 16), mul_comm _ v, Real.exp_mul]
    exact hv
  filter_upwards [eventually_ge_atTop (16 * cutoff (max N 1)),
    eventually_ge_atTop (16 : ℝ),
    (tendsto_rpow_atTop hp).eventually (eventually_ge_atTop (1 + 14400 / (4*ε)))]
    with y hN' hy hlarge
  have hy0 : 0 < y := by linarith only [hy]
  have hx : cutoff (max N 1) ≤ y / 16 := by linarith only [hN']
  obtain ⟨n, hn, hl, hu⟩ := bracket_fourth hx
  obtain ⟨hnN, hn1⟩ := max_le_iff.mp hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hmono : cutoff n ≤ cutoff (n+1) := by
    unfold cutoff
    rw [Nat.cast_add, Nat.cast_one]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 4
  have hstep : cutoff (n+1) ≤ 16 * cutoff n := by
    unfold cutoff
    rw [Nat.cast_add, Nat.cast_one]
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1)
      (by linarith only [hn'] : (n:ℝ)+1 ≤ 2*(n:ℝ)) 4).trans_eq (by ring)
  have hlo : cutoff (n+1) ≤ y := by linarith only [hl, hstep]
  have hhi : y ≤ 256 * cutoff n := by linarith only [hu, hstep]
  have hs := Real.sqrt_pos.mpr hy0
  have hend (m : ℕ) (hm : n ≤ m) (hmlo : cutoff m ≤ y) (hmhi : y ≤ 256 * cutoff m) :
      err d (cutoff m) - err d (cutoff (2*m)) ≤ y ^ (4*ε) / Real.sqrt y := by
    have hzero : 0 ≤ allowance (ε/2) (2*m) := by unfold allowance cutoff; positivity
    refine ((hN m (hnN.trans hm)).trans (sub_le_self _ hzero)).trans ?_
    apply (le_div_iff₀ hs).mpr
    rw [mul_comm]
    exact scale_allowance (hn1.trans hm) hp hmlo hmhi
  have hbound := annular_chord d n hn1 hl hu
  rw [show 16 * (y / 16) = y by ring] at hbound
  have hends := max_le (hend n le_rfl (hmono.trans hlo) hhi)
    (hend (n+1) (Nat.le_succ n) hlo (hhi.trans (mul_le_mul_of_nonneg_left hmono (by norm_num))))
  have hloss := scale_transition hn1 hp hy hlo hhi
  have hsum : err d (y/16) - err d y ≤ y ^ (4*ε) / Real.sqrt y +
      450 * Real.log (16 * cutoff (n+1)) / (n:ℝ)^2 :=
    hbound.trans (add_le_add hends le_rfl)
  calc
    _ ≤ (y ^ (4*ε) * y ^ (4*ε)) / Real.sqrt y := by
      apply (le_div_iff₀ hs).mpr
      rw [mul_comm]
      have hscaled := mul_le_mul_of_nonneg_left hsum hs.le
      have hcancel : Real.sqrt y * (y ^ (4*ε) / Real.sqrt y) = y ^ (4*ε) := by field_simp
      rw [mul_add, hcancel] at hscaled
      have hm := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hy0.le (4*ε))
      linarith only [hscaled, hloss, hm]
    _ = _ := by
      rw [← Real.rpow_add hy0, div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hy0.le,
        ← Real.rpow_add hy0]
      congr 1
      unfold rate
      ring

open Complex DirichletCharacter

/-- The order formula from the compact one-sided criterion still detects
all zeros in the open strip after taking the annular difference. -/
private theorem entireL_ne_zero_of_annular_le {M : ℕ} [NeZero M] {a : ZMod M}
    {β : ℝ} (hβ : 1 / 2 < β) (ha : IsUnit a)
    (h : ∀ d : Nat.Primes, (d.1 : ZMod M) = a →
      (d.1 % 8 = 7 ∧ M.Coprime d.1) ∧ ∀ᶠ v : ℝ in atTop,
        primeError d.1 M (Real.exp (v - Real.log 16)) - primeError d.1 M (Real.exp v)
          ≤ Real.exp ((β - 1) * v))
    (ρ : ℂ) (hρ : β < ρ.re) (χ : DirichletCharacter ℂ M) : entireL χ ρ ≠ 0 := by
  rcases le_or_gt 1 ρ.re with hu | hu
  · exact entireL_ne_zero χ hu
  obtain ⟨d, hd, hZ⟩ := exists_entireL_quadTwist_ne_zero |ρ.im| hβ ha
    (fun p hp => (h p hp).1)
  have hβ0 : 0 < β := by linarith
  let N (s : ℂ) := ∑ ξ : DirichletCharacter ℂ M, analyticOrderNatAt (entireL ξ) s
  let R (s : ℂ) := (∑ ξ : DirichletCharacter ℂ M,
    ((analyticOrderNatAt (entireL ξ) s : ℂ) -
      (analyticOrderNatAt (entireL (quadTwist ξ d.1)) s : ℂ))) /
        (Nat.totient M : ℂ) / (s * (1 - s))
  have hpol : IsPolar (fun v : ℝ => primeError d.1 M (Real.exp v)) R :=
    isPolar_primeError (d := d.1) (M := M) (h d hd).1.1 (h d hd).1.2
  have hR (s : ℂ) (hs : β ≤ s.re) (hi : |s.im| ≤ |ρ.im|) :
      R s = (N s : ℂ) / (Nat.totient M : ℂ) / (s * (1 - s)) := by
    have hz (ξ : DirichletCharacter ℂ M) :
        analyticOrderNatAt (entireL (quadTwist ξ d.1)) s = 0 :=
      (tendsto_sub_mul_logDeriv_entireL _).1.mpr (hZ ξ s hs hi)
    simp only [R, N, hz, Nat.cast_zero, sub_zero, Nat.cast_sum]
  have hsign (x : ℝ) (hx : β < x) (hx1 : x < 1) : 0 ≤ (R x).re := by
    rw [hR x (by simpa using hx.le) (by simp)]
    have he : (((N x : ℝ) / (Nat.totient M : ℝ) / (x * (1 - x)) : ℝ) : ℂ) =
        (N x : ℂ) / (Nat.totient M : ℂ) / ((x : ℂ) * (1 - (x : ℂ))) := by
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_natCast]
    rw [← he, Complex.ofReal_re]
    exact div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (hβ0.trans hx).le (sub_nonneg.mpr hx1.le))
  have hright (x : ℝ) (hx : 1 ≤ x) : R x = 0 := by
    have hz {m : ℕ} [NeZero m] (ξ : DirichletCharacter ℂ m) :
        analyticOrderNatAt (entireL ξ) (x : ℂ) = 0 :=
      (tendsto_sub_mul_logDeriv_entireL ξ).1.mpr
        (entireL_ne_zero ξ (s := (x : ℂ)) (by simpa using hx))
    simp [R, hz]
  have hzero : R ρ = 0 := residue_zero hpol hβ0
    (Real.log_pos (by norm_num : (1 : ℝ) < 16)) hsign hright (h d hd).2 hρ hu
  rw [hR ρ hρ.le le_rfl] at hzero
  have hρ0 : ρ ≠ 0 := by
    intro he
    have ht := hβ0.trans hρ
    rw [he, Complex.zero_re] at ht
    exact (lt_irrefl _ ht)
  have hρ1 : 1 - ρ ≠ 0 := sub_ne_zero.mpr (by
    intro he
    rw [← he, Complex.one_re] at hu
    exact (lt_irrefl _ hu))
  have hφ : (Nat.totient M : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos M)).ne'
  have hN0 : (N ρ : ℂ) = 0 :=
    (div_eq_zero_iff.mp ((div_eq_zero_iff.mp hzero).resolve_right
      (mul_ne_zero hρ0 hρ1))).resolve_right hφ
  have hN : N ρ = 0 := by exact_mod_cast hN0
  have hle : analyticOrderNatAt (entireL χ) ρ ≤ N ρ :=
    Finset.single_le_sum (f := fun ξ : DirichletCharacter ℂ M =>
      analyticOrderNatAt (entireL ξ) ρ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ χ)
  exact (tendsto_sub_mul_logDeriv_entireL χ).1.mp
    (le_antisymm (hle.trans hN.le) (Nat.zero_le _))

/-- The principal-character and reflection argument of RHCriterion,
using the annular Landau criterion directly. -/
theorem rh_of_annuli (ha : Annuli) : _root_.RiemannHypothesis := by
  have halfPlane (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
    intro hz
    have hinduced : entireL (1 : DirichletCharacter ℂ 18480) s = 0 := by
      have hprincipal : entireL (1 : DirichletCharacter ℂ 18480) = LFunctionTrivChar₁ 18480 := by
        simp [entireL]
      rw [hprincipal, LFunctionTrivChar₁, Function.update_of_ne hs1]
      simp only [LFunctionTrivChar_eq_mul_riemannZeta (N := 18480) hs1, hz, mul_zero]

    let ε : ℝ := (min s.re 1 - 1 / 2) / 64
    have hpos : (1 / 2 : ℝ) < min s.re 1 := lt_min hs (by norm_num)
    have hl := min_le_left s.re (1 : ℝ)
    have hr := min_le_right s.re (1 : ℝ)
    have hε : 0 < ε / 6 ∧ ε < 1 / 100 := by
      dsimp [ε]
      constructor <;> linarith
    have hβ : 1 / 2 < 8 * ε + (2 : ℝ)⁻¹ := by dsimp [ε]; linarith
    have hgap : 8 * ε + (2 : ℝ)⁻¹ < s.re := by dsimp [ε]; linarith
    have hu : IsUnit (9239 : ZMod 18480) :=
      .of_mul_eq_one (9239 : ZMod 18480) (by
        change (9239 * 9239 : Fin 18480) = 1
        exact Fin.ext rfl)

    refine entireL_ne_zero_of_annular_le hβ hu (fun d hd ↦ ?_) s hgap
      (1 : DirichletCharacter ℂ 18480) hinduced
    let P : Parameters := ⟨18480, d.1, dvd_refl _, d.2, RHInterchange.auxPrimeCongruences d hd⟩
    exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩, annular_eventually ha d hd ε hε⟩
  intro s hz htriv hsOne
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have hGamma : Gammaℝ s ≠ 0 := by
    intro hg
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hg
    cases n with
    | zero => exact hs0 (by simpa using hn)
    | succ n =>
        apply htriv
        refine ⟨n, ?_⟩
        simpa only [Nat.cast_succ, neg_mul] using hn
  have hcomp : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0] at hz
    simpa only [zero_mul] using (div_eq_iff hGamma).mp hz
  have hreflect : riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr hsOne.symm),
      completedRiemannZeta_one_sub, hcomp, zero_div]
  apply le_antisymm
  · exact le_of_not_gt fun hright => halfPlane s hright hsOne hz
  · apply le_of_not_gt
    intro hleft
    exact halfPlane (1 - s) (by
      rw [Complex.sub_re, Complex.one_re]
      linarith) (by intro eq; apply hs0; exact sub_eq_self.mp eq) hreflect


/-- The arithmetic estimate is the sole hypothesis. -/
theorem rh_of_growth (hg : Growth) : _root_.RiemannHypothesis :=
  rh_of_annuli (annuli_of_deficit hg)

end
end RHRed.AnnularLandau

#check RHRed.AnnularLandau.rh_of_annuli
#check RHRed.AnnularLandau.rh_of_growth
#print axioms RHRed.AnnularLandau.polar_difference
#print axioms RHRed.AnnularLandau.residue_zero
#print axioms RHRed.AnnularLandau.annular_chord
#print axioms RHRed.AnnularLandau.annular_eventually
#print axioms RHRed.AnnularLandau.rh_of_annuli
#print axioms RHRed.AnnularLandau.rh_of_growth
