import RHCriterion

/-!
# Fourth-power sampling for the signed prime criterion

In the squared radial variable x the 4D harmonic coordinate is 1/x.
The interpolation proof uses the finite prime expansion directly.
The finite expansion of primeError is from the compact project by Levent Alpöge
with Claude. The input to the final implication is one good point in every late shell.
-/

set_option autoImplicit false

namespace RHRed.RadialShell
open Filter

/-- In x = r², the 4D harmonic coordinate is 1/x. A positive part of an
affine function of that coordinate lies below its harmonic interpolant. -/
private theorem hinge {a x b l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hs : l + r = 1) (hm : ∀ t : ℝ, l * (t/a) + r * (t/b) = t/x)
    (z t : ℝ) :
    (z - t/x)⁺ ≤ l * (z - t/a)⁺ + r * (z - t/b)⁺ := by
  simp only [posPart_def]
  apply sup_le
  · calc
      z - t/x = l * (z - t/a) + r * (z - t/b) := by
        rw [← hm t]
        linear_combination (-z) * hs
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left le_sup_left hl)
        (mul_le_mul_of_nonneg_left le_sup_left hr)
  · exact add_nonneg (mul_nonneg hl le_sup_right) (mul_nonneg hr le_sup_right)

/-- The only interpolation cost comes from the logarithm.
Use the same integer cutoff at all three points. -/
theorem chord_exact (d : Nat.Primes) {a x b : ℝ} (ha : 0 < a) (hax : a ≤ x)
    (hxb : x ≤ b) (hab : a < b) :
    primeError d.1 18480 x ≤ max (primeError d.1 18480 a) (primeError d.1 18480 b)
      + (x-a)*(b-x)/x^2 / (Nat.totient 18480 : ℝ) := by
  have hx := ha.trans_le hax
  have hb := hx.trans_le hxb
  have hd := sub_pos.mpr hab
  let l := a*(b-x)/(x*(b-a))
  let r := b*(x-a)/(x*(b-a))
  have hl : 0 ≤ l := div_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hxb)) (by positivity)
  have hr : 0 ≤ r := div_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hax)) (by positivity)
  have hs : l+r = 1 := by unfold l r; field_simp; ring
  have hm (t : ℝ) : l*(t/a) + r*(t/b) = t/x := by
    unfold l r
    field_simp; ring
  obtain ⟨N, hN⟩ := exists_nat_gt b
  let F (z : ℝ) := ∑ ν ∈ Finset.Icc 1 N,
    lambdaClass d.1 18480 ν * ((N : ℝ) / ν - (N : ℝ) / z)⁺ / (N : ℝ)
  have hf : F x ≤ l * F a + r * F b := by
    unfold F
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ν _ => ?_
    have hp := (lambdaClass_nonneg_and_abs_le d.1 18480 ν).1
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hinge hl hr hs hm ((N : ℝ)/ν) N) hp) (Nat.cast_nonneg N)).trans_eq ?_
    ring
  have hlog (z : ℝ) (hz : 0 < z) : Real.log z - Real.log x ≤ z/x - 1 := by
    rw [← Real.log_div hz.ne' hx.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hz hx)
  let err := (x-a)*(b-x)/x^2
  have he : l*Real.log a + r*Real.log b - Real.log x ≤ err := by
    calc
      _ = l*(Real.log a - Real.log x) + r*(Real.log b - Real.log x) := by
        linear_combination Real.log x * hs
      _ ≤ l*(a/x - 1) + r*(b/x - 1) := add_le_add
        (mul_le_mul_of_nonneg_left (hlog a ha) hl) (mul_le_mul_of_nonneg_left (hlog b hb) hr)
      _ = err := by unfold l r err; field_simp; ring
  let f : ℝ := Nat.totient 18480
  have hdiv := div_le_div_of_nonneg_right he (show 0 ≤ f from Nat.cast_nonneg _)
  let K := (logDerivMean d.1 18480 1).re
  calc
    _ ≤ l * primeError d.1 18480 a + r * primeError d.1 18480 b + err / f := by
      rw [primeError_eq_sum (d := d.1) (M := 18480) N hx (hxb.trans hN.le),
        primeError_eq_sum (d := d.1) (M := 18480) N ha (hab.le.trans hN.le),
        primeError_eq_sum (d := d.1) (M := 18480) N hb hN.le]
      change F x - Real.log x / f - K ≤
        l * (F a - Real.log a / f - K) + r * (F b - Real.log b / f - K) + err / f
      linear_combination hf + hdiv + K * hs
    _ ≤ _ := by
      let B := max (primeError d.1 18480 a) (primeError d.1 18480 b)
      have hp : l * primeError d.1 18480 a + r * primeError d.1 18480 b ≤ B := by
        calc
          _ ≤ l * B + r * B := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hl)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hr)
          _ = B := by rw [← add_mul, hs, one_mul]
      exact add_le_add hp le_rfl

/-- A version with the modulus absorbed into the error. -/
theorem chord (d : Nat.Primes) {a x b : ℝ} (ha : 0 < a) (hax : a ≤ x)
    (hxb : x ≤ b) (hab : a < b) :
    primeError d.1 18480 x ≤ max (primeError d.1 18480 a) (primeError d.1 18480 b)
      + (x-a)*(b-x)/x^2 := by
  have hf : 1 ≤ (Nat.totient 18480 : ℝ) := by
    have hu : 1 ≤ Nat.totient 18480 := Nat.totient_pos.mpr (by decide)
    exact_mod_cast hu
  have e0 : 0 ≤ (x-a)*(b-x)/x^2 := div_nonneg (mul_nonneg (sub_nonneg.mpr hax)
    (sub_nonneg.mpr hxb)) (sq_nonneg _)
  exact (chord_exact d ha hax hxb hab).trans (add_le_add le_rfl (div_le_self e0 hf))

/-- One successful real argument in each fourth-power interval. -/
def ShellBound : Prop :=
  ∀ d : Nat.Primes, (d.1 : ZMod 18480) = 9239 →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop, ∃ y : ℝ,
      (j : ℝ)^4 ≤ y ∧ y ≤ ((j : ℝ)+1)^4 ∧
        Real.sqrt y * primeError d.1 18480 y ≤ (j : ℝ)^δ

private theorem fourth_gap {s : ℝ} (hs : 3 ≤ s) :
    (s+3)^4 - s^4 ≤ 96*s^3 := by
  have h : 0 ≤ s := by linarith
  calc
    _ ≤ 12*(s+3)^3 := by
      have hp : 0 ≤ 54*s^2 + 216*s + 243 := by positivity
      linear_combination hp
    _ ≤ 12*(2*s)^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by norm_num)
    _ = _ := by ring

/-- Two samples in the outer shells bracket a whole middle shell.
Use coarse constants so that only polynomial inequalities are needed. -/
theorem between (d : Nat.Primes) {s a b x R : ℝ} (hs : 3 ≤ s)
    (ha : s^4 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (hb : b ≤ (s+3)^4)
    (hab : a < b) (hR : 0 ≤ R)
    (ea : Real.sqrt a * primeError d.1 18480 a ≤ R)
    (eb : Real.sqrt b * primeError d.1 18480 b ≤ R) :
    Real.sqrt x * primeError d.1 18480 x ≤ 4*R + 36864 := by
  have sp : 0 < s := by linarith
  have ap : 0 < a := lt_of_lt_of_le (by positivity) ha
  have sx : Real.sqrt x ≤ 4*s^2 := by
    have hu : x ≤ ((2*s)^2)^2 := by
      calc
        x ≤ (s+3)^4 := hxb.trans hb
        _ ≤ (2*s)^4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
        _ = _ := by ring
    calc
      Real.sqrt x ≤ Real.sqrt (((2*s)^2)^2) := Real.sqrt_le_sqrt hu
      _ = (2*s)^2 := Real.sqrt_sq (sq_nonneg _)
      _ = _ := by ring
  have point {z : ℝ} (hz : s^4 ≤ z)
      (e : Real.sqrt z * primeError d.1 18480 z ≤ R) :
      primeError d.1 18480 z ≤ R/s^2 := by
    have low : s^2 ≤ Real.sqrt z := by
      have hh : (s^2)^2 ≤ z := by rw [← pow_mul]; exact hz
      simpa only [Real.sqrt_sq (sq_nonneg s)] using Real.sqrt_le_sqrt hh
    have zp : 0 < Real.sqrt z := lt_of_lt_of_le (by positivity) low
    calc
      _ ≤ R / Real.sqrt z := (le_div_iff₀ zp).mpr (by rw [mul_comm]; exact e)
      _ ≤ _ := div_le_div_of_nonneg_left hR (by positivity) low
  have bound := max_le (point ha ea) (point (ha.trans hab.le) eb)
  have gap := fourth_gap hs
  have num : (x-a)*(b-x) ≤ (96*s^3)*(96*s^3) :=
    mul_le_mul (by linarith only [gap, ha, hxb, hb]) (by linarith only [gap, ha, hax, hb])
      (sub_nonneg.mpr hxb) (by positivity)
  have er : (x-a)*(b-x)/x^2 ≤ (96*s^3)*(96*s^3)/(s^4)^2 :=
    (div_le_div_of_nonneg_right num (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (ha.trans hax) 2))
  calc
    _ ≤ Real.sqrt x * (R/s^2 + (96*s^3)*(96*s^3)/(s^4)^2) :=
      mul_le_mul_of_nonneg_left ((chord d ap hax hxb hab).trans
        (add_le_add bound er)) (Real.sqrt_nonneg x)
    _ ≤ 4*s^2 * (R/s^2 + (96*s^3)*(96*s^3)/(s^4)^2) :=
      mul_le_mul_of_nonneg_right sx (by positivity)
    _ = _ := by field_simp; ring

private theorem brackets {x : ℝ} {N : ℕ} (hx : ((N : ℝ)+1)^4 ≤ x) :
    ∃ j : ℕ, N ≤ j ∧ ((j : ℝ)+1)^4 ≤ x ∧ x < ((j : ℝ)+2)^4 := by
  let t := Real.sqrt (Real.sqrt x)
  have xp : 0 ≤ x := le_trans (by positivity) hx
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht4 : t^4 = x := by
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul]
    unfold t
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt xp]
  have low : (N : ℝ)+1 ≤ t := by
    by_contra! h
    have h4 : t^4 < ((N : ℝ)+1)^4 := pow_lt_pow_left₀ h ht (by decide)
    exact (not_lt_of_ge hx) (ht4.symm.trans_lt h4)
  have hN : N+1 ≤ ⌊t⌋₊ := by
    apply Nat.le_floor
    simpa only [Nat.cast_add, Nat.cast_one] using low
  let j := ⌊t⌋₊ - 1
  have hj : j+1 = ⌊t⌋₊ := by unfold j; omega
  have he : (j : ℝ)+1 = (⌊t⌋₊ : ℝ) := by exact_mod_cast hj
  refine ⟨j, by omega, ?_, ?_⟩
  · rw [he, ← ht4]
    exact pow_le_pow_left₀ (by positivity) (Nat.floor_le ht) _
  · have hhi : t < (j : ℝ)+2 := by linarith only [he, Nat.lt_floor_add_one t]
    exact ht4.symm.trans_lt (pow_lt_pow_left₀ hhi ht (by decide))

/-- The arithmetic input may depend on the auxiliary prime and exponent. -/
theorem fixed_of_shell (H : ShellBound) : RHInterchange.FixedPrimeBound := by
  intro d hd ε hε
  have hp : 0 < 4*ε := by linarith [hε.1]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (H d hd (4*ε) hp)
  filter_upwards [eventually_ge_atTop ((((N+3 : ℕ) : ℝ)+1)^4),
    (tendsto_rpow_atTop hp).eventually (eventually_ge_atTop (36868 : ℝ))] with x hx hlarge
  obtain ⟨j, hj, h1, h2⟩ := brackets (N := N+3) hx
  obtain ⟨a, ha, ha', ea⟩ := hN j (by omega)
  obtain ⟨b, hb, hb', eb⟩ := hN (j+2) (by omega)
  push_cast at hb hb' eb
  have hs : (3:ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
  have hax := ha'.trans h1
  have hxb := h2.trans_le hb
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) h1
  have hr : (j:ℝ)+2 ≤ x := by
    have h : 1 ≤ (j:ℝ)+1 := by linarith
    have hsq : ((j:ℝ)+1)^2 ≤ ((j:ℝ)+1)^4 := pow_le_pow_right₀ h (by decide)
    have hlow : (j:ℝ)+2 ≤ ((j:ℝ)+1)^2 := by
      have hn : 1 ≤ (j:ℝ) := by linarith only [hs]
      linear_combination hn + sq_nonneg (j:ℝ)
    exact hlow.trans (hsq.trans h1)
  have hb3 : b ≤ ((j:ℝ)+3)^4 := by
    rw [show (j:ℝ)+3 = (j:ℝ)+2+1 by ring]
    exact hb'
  have he := between d hs ha hax hxb.le hb3 (hax.trans_lt hxb) (Real.rpow_nonneg hx0.le (4*ε))
    (ea.trans (Real.rpow_le_rpow (by positivity) (by linarith : (j:ℝ) ≤ x) hp.le))
    (eb.trans (Real.rpow_le_rpow (by positivity) hr hp.le))
  have hsx := Real.sqrt_pos.2 hx0
  calc
    _ ≤ (x ^ (4*ε) * x ^ (4*ε)) / Real.sqrt x := by
      apply (le_div_iff₀ hsx).mpr
      rw [mul_comm (primeError d.1 18480 x)]
      have hv : 36868 ≤ x ^ (4*ε) := hlarge
      have hv1 : 1 ≤ x ^ (4*ε) := by linarith only [hv]
      have hprod := mul_nonneg (sub_nonneg.mpr hv) (Real.rpow_nonneg hx0.le (4*ε))
      exact he.trans (by linear_combination hprod + 36864 * hv1)
    _ = _ := by
      rw [← Real.rpow_add hx0, div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hx0.le,
        ← Real.rpow_add hx0]
      congr 1
      ring

/-- At fixed fourth powers, the original pointwise estimate gives the
normalized shell bound after rescaling the exponent. -/
theorem shell_of_fixed (H : RHInterchange.FixedPrimeBound) : ShellBound := by
  intro d hd δ hδ
  let ε := min (1/200 : ℝ) (δ/32)
  have he : 0 < ε := lt_min (by norm_num) (div_pos hδ (by norm_num))
  have hsmall : ε ≤ 1/200 := min_le_left _ _
  have hδ' : ε ≤ δ/32 := min_le_right _ _
  have hε : 0 < ε/6 ∧ ε < 1/100 := ⟨div_pos he (by norm_num), by linarith only [hsmall]⟩
  obtain ⟨X, hX⟩ := eventually_atTop.1 (H d hd ε hε)
  obtain ⟨N, hN⟩ := exists_nat_gt X
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1:ℕ)] with j hj hj1
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj1
  have hj0 : 0 < (j:ℝ) := zero_lt_one.trans_le h1
  have hpow : (j:ℝ) ≤ (j:ℝ)^4 := by
    simpa only [pow_one] using (pow_le_pow_right₀ h1 (by decide : (1:ℕ) ≤ 4))
  have hlarge := hN.le.trans ((show (N:ℝ) ≤ j by exact_mod_cast hj).trans hpow)
  refine ⟨(j:ℝ)^4, le_rfl, pow_le_pow_left₀ hj0.le (by linarith) 4, ?_⟩
  have hp : 0 < (j:ℝ)^4 := by positivity
  refine (mul_le_mul_of_nonneg_left (hX _ hlarge) (Real.sqrt_nonneg _)).trans ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp, ← Real.rpow_natCast, ← Real.rpow_mul hj0.le]
  apply Real.rpow_le_rpow_of_exponent_le h1
  push_cast
  linarith only [hδ']

theorem shell_iff_fixed : ShellBound ↔ RHInterchange.FixedPrimeBound :=
  ⟨fixed_of_shell, shell_of_fixed⟩

/-- This conclusion retains the shell hypothesis. -/
theorem rh_of_shell (H : ShellBound) : _root_.RiemannHypothesis :=
  RHInterchange.fromFixedBound (fixed_of_shell H)

end RHRed.RadialShell

#print axioms RHRed.RadialShell.chord_exact
#print axioms RHRed.RadialShell.between
#print axioms RHRed.RadialShell.fixed_of_shell
#print axioms RHRed.RadialShell.shell_of_fixed
#print axioms RHRed.RadialShell.shell_iff_fixed
#print axioms RHRed.RadialShell.rh_of_shell
