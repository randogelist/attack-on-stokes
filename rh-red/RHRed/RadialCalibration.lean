import RHRed.RadialDescent

/-!
# Finite calibration of the fourth-power annulus

All summands outside the selected primes are retained until their sign is known.
The last theorem uses only Growth to establish the dyadic increment bound.
-/
set_option autoImplicit false

namespace RHRed.RadialDescent

private theorem totient_eq : Nat.totient 18480 = 3840 := by
  rw [show (18480 : ℕ) = 16 * (3 * (5 * (7 * 11))) by rfl,
      Nat.totient_mul (by decide : Nat.Coprime 16 (3 * (5 * (7 * 11)))),
      Nat.totient_mul (by decide : Nat.Coprime 3 (5 * (7 * 11))),
      Nat.totient_mul (by decide : Nat.Coprime 5 (7 * 11)),
      Nat.totient_mul (by decide : Nat.Coprime 7 11)] <;> decide

private theorem selected_weight (d : Nat.Primes) {n p : ℕ} (h : p ∈ primeSet d.1 n) :
    lambdaClass d.1 18480 p = 2 * Real.log (p : ℝ) := by
  obtain ⟨_, hp, hc, hns⟩ := mem_primeSet.mp h
  have hclass : (p : ZMod 18480) = 1 := by
    rw [← ZMod.natCast_mod p 18480, hc, Nat.cast_one]
  have hχ : chiK d.1 p = -1 := by
    rw [chiK_eq_legendreSym, legendreSym.eq_neg_one_iff']
    rintro ⟨z, hz⟩
    apply hns z.val (Finset.mem_range.mpr z.val_lt)
    rw [← ZMod.val_natCast, ← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val,
      pow_two, hz]
  have hm : p ∈ {k : ℕ | (k : ZMod 18480) = 1} := hclass
  rw [lambdaClass, ArithmeticFunction.vonMangoldt.residueClass,
    Set.indicator_of_mem hm, ArithmeticFunction.vonMangoldt_apply_prime hp, hχ]
  push_cast
  ring

private theorem bits_le (d n : ℕ) :
    (bits d n : ℝ) * Real.log 2 ≤
      ∑ p ∈ primeSet d n, (multiplicity n p : ℝ) * Real.log p := by
  have hp (p : ℕ) (h : p ∈ primeSet d n) : 0 < p :=
    (mem_primeSet.mp h).2.1.pos
  have hn : 0 < ∏ p ∈ primeSet d n, p ^ multiplicity n p :=
    Finset.prod_pos fun p h => pow_pos (hp p h) _
  have hb : (2 : ℝ) ^ bits d n ≤ ∏ p ∈ primeSet d n, (p : ℝ) ^ multiplicity n p := by
    unfold bits
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hz (p : ℕ) (h : p ∈ primeSet d n) : (p : ℝ) ^ multiplicity n p ≠ 0 :=
    (pow_pos (show 0 < (p : ℝ) by exact_mod_cast hp p h) _).ne'
  have H := Real.log_le_log (by positivity) hb
  rw [Real.log_prod (f := fun p : ℕ => (p : ℝ) ^ multiplicity n p) hz] at H
  simpa only [Real.log_pow] using H

private noncomputable def rise (A p : ℕ) : ℝ :=
  ((A : ℝ) / p - 1)⁺ - ((A : ℝ) / p - 16)⁺

private theorem rise_nonneg (A p : ℕ) : 0 ≤ rise A p := by
  unfold rise
  simp only [posPart_def]
  exact sub_nonneg.mpr (sup_le_sup_right (by linarith) _)

private theorem multiplicity_le {n p : ℕ} (hp : 0 < p) (hA : p ≤ 16*n^4) :
    (multiplicity n p : ℝ) ≤ (n : ℝ)^2 * rise (16*n^4) p := by
  have hlo : n^2 ≤ 16*n^6 / p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    exact (Nat.mul_le_mul_left (n^2) hA).trans_eq (by ring)
  have hmul : (multiplicity n p + n^2) * p ≤ 16*n^6 := by
    apply (Nat.le_div_iff_mul_le hp).mp
    unfold multiplicity
    exact (Nat.add_le_add_right (min_le_right _ _) _).trans_eq (Nat.sub_add_cancel hlo)
  have hmul' : ((multiplicity n p : ℝ) + (n : ℝ)^2) * p ≤
      (n : ℝ)^2 * ((16*n^4 : ℕ) : ℝ) := by
    have hu : ((multiplicity n p : ℝ) + (n : ℝ)^2) * p ≤ 16*(n : ℝ)^6 := by
      exact_mod_cast hmul
    exact hu.trans_eq (by push_cast; ring)
  have hcap : (multiplicity n p : ℝ) ≤ 15*(n : ℝ)^2 := by
    exact_mod_cast (show multiplicity n p ≤ 15*n^2 from min_le_left _ _)
  let a := ((16*n^4 : ℕ) : ℝ) / p
  have hlin : (multiplicity n p : ℝ) ≤ (n : ℝ)^2 * (a - 1) := by
    unfold a
    rw [mul_sub, mul_one, ← mul_div_assoc, le_sub_iff_add_le]
    exact (le_div_iff₀ (by exact_mod_cast hp : 0 < (p : ℝ))).mpr hmul'
  change (multiplicity n p : ℝ) ≤ (n : ℝ)^2 * ((a - 1)⁺ - (a - 16)⁺)
  simp only [posPart_def]
  have hu := mul_le_mul_of_nonneg_left (le_sup_left : a - 1 ≤ (a - 1) ⊔ 0) (sq_nonneg (n : ℝ))
  by_cases h : a ≤ 16
  · rw [sup_eq_right.mpr (sub_nonpos.mpr h), sub_zero]
    exact hlin.trans hu
  · rw [sup_eq_left.mpr (sub_nonneg.mpr (le_of_not_ge h)), mul_sub]
    linarith only [hu, hcap]

private noncomputable def gain (d : Nat.Primes) (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.Icc 1 (16*n^4),
    lambdaClass d.1 18480 p * rise (16*n^4) p / ((16*n^4 : ℕ) : ℝ)

private theorem bits_le_gain (d : Nat.Primes) (n : ℕ) (hn : 1 ≤ n) :
    (bits d.1 n : ℝ) * Real.log 2 ≤ 8 * (n : ℝ)^6 * gain d n := by
  let A := 16*n^4
  let f (p : ℕ) := lambdaClass d.1 18480 p * rise A p / (A : ℝ)
  have hsub : primeSet d.1 n ⊆ Finset.Icc 1 A := by
    intro p hp
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (mem_primeSet.mp hp).1
    exact Finset.mem_Icc.mpr ⟨by omega, hu⟩
  have hfg : ∑ p ∈ primeSet d.1 n, f p ≤ gain d n := by
    change _ ≤ ∑ p ∈ Finset.Icc 1 A, f p
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro p _ _
    exact div_nonneg (mul_nonneg (lambdaClass_nonneg_and_abs_le d.1 18480 p).1
      (rise_nonneg A p)) (Nat.cast_nonneg A)
  refine (bits_le d.1 n).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hfg (by positivity : 0 ≤ 8 * (n : ℝ)^6)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hsub hp)
  have hlog := Real.log_nonneg (by exact_mod_cast hl : (1 : ℝ) ≤ p)
  refine (mul_le_mul_of_nonneg_right (multiplicity_le hl hu) hlog).trans_eq ?_
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hA : (A : ℝ) = 16 * (n : ℝ)^4 := by simp [A]
  change (n : ℝ)^2 * rise A p * Real.log p =
    8 * (n : ℝ)^6 * (lambdaClass d.1 18480 p * rise A p / (A : ℝ))
  rw [selected_weight d hp, hA]
  field_simp <;> ring

private theorem error_step (d : Nat.Primes) (n : ℕ) (hn : 1 ≤ n) :
    err d (cutoff n) - err d (cutoff (2*n)) = Real.log 2 / 960 - gain d n := by
  let A := 16*n^4
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hx : 0 < cutoff n := pow_pos hn' 4
  have hA : (A : ℝ) = 16 * cutoff n := by simp [A, cutoff]
  have hy : cutoff (2*n) = (A : ℝ) := by
    rw [hA]
    unfold cutoff
    push_cast
    ring
  have hb : 0 < (A : ℝ) := by rw [hA]; positivity
  have hxa : cutoff n ≤ (A : ℝ) := by rw [hA]; linarith only [hx]
  have hdiv : (A : ℝ) / cutoff n = 16 := (div_eq_iff hx.ne').mpr hA
  have hlog : Real.log (A : ℝ) = 4 * Real.log 2 + Real.log (cutoff n) := by
    rw [hA, Real.log_mul (by norm_num) hx.ne', show (16 : ℝ) = 2^(4 : ℕ) by norm_num,
      Real.log_pow]
    norm_num
  have hφ : (Nat.totient 18480 : ℝ) = 3840 := by exact_mod_cast totient_eq
  let F (c : ℝ) := ∑ p ∈ Finset.Icc 1 A,
    lambdaClass d.1 18480 p * ((A : ℝ) / p - c)⁺ / (A : ℝ)
  have hs : gain d n = F 1 - F 16 := by
    unfold gain F
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    change lambdaClass d.1 18480 p * rise A p / (A : ℝ) = _
    rw [rise, mul_sub, sub_div]
  unfold err
  rw [hy, primeError_eq_sum (d := d.1) (M := 18480) A hx hxa,
      primeError_eq_sum (d := d.1) (M := 18480) A hb le_rfl,
      hdiv, div_self hb.ne', hlog, hφ, hs]
  change (F 16 - Real.log (cutoff n) / 3840 - (logDerivMean d.1 18480 1).re) -
    (F 1 - (4 * Real.log 2 + Real.log (cutoff n)) / 3840 - (logDerivMean d.1 18480 1).re) = _
  ring

/-- This sharper finite estimate uses only primality of the auxiliary modulus. -/
theorem calibrated_step (d : Nat.Primes) (n : ℕ) (hn : 1 ≤ n) :
    960 * (n : ℝ)^6 * (err d (cutoff n) - err d (cutoff (2*n))) ≤
      (deficit d.1 n : ℝ) * Real.log 2 := by
  have hnat : n^6 ≤ deficit d.1 n + 120 * bits d.1 n := by unfold deficit; omega
  have hcast : (n : ℝ)^6 ≤ (deficit d.1 n : ℝ) + 120 * (bits d.1 n : ℝ) := by
    exact_mod_cast hnat
  have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hc := mul_le_mul_of_nonneg_right hcast hlog
  have hg := bits_le_gain d n hn
  rw [error_step d n hn]
  linear_combination hc + 120 * hg

theorem finiteCalibration : Calibration := by
  intro d _ n hn
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have h0 : (0 : ℝ) ≤ deficit d.1 n := Nat.cast_nonneg _
  have h := (calibrated_step d n hn).trans (mul_le_of_le_one_right h0 hlog)
  linarith only [h, h0]

/-- No hypothesis about the value at infinity enters this estimate. -/
theorem annuli_of_deficit (hg : Growth) : Annuli :=
  annuli_of_growth finiteCalibration hg

end RHRed.RadialDescent

#check RHRed.RadialDescent.finiteCalibration
#print axioms RHRed.RadialDescent.calibrated_step
#print axioms RHRed.RadialDescent.finiteCalibration
#print axioms RHRed.RadialDescent.annuli_of_deficit
