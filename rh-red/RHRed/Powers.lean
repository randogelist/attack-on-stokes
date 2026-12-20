import Lib.Analytic.Primes.AuxiliaryPrimes

/-!
The prime window theorem below adapts Lib/Analytic/Primes/AuxiliaryPrimes.lean
from the compact edition of Levent Alpöge's GRH proof, copyright 2026 Anthropic,
PBC, Apache License 2.0. See the compact project's NOTICE and LICENSE linked in
the rh-red README. This version replaces the estimate for higher prime powers
by an absolutely convergent product and retains the zero-free disc argument.
-/

namespace RHRed.Powers

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory LSeries Finset Real
  Topology vonMangoldt Polynomial ZMod MulChar

/-- Each nonprime with nonzero Mangoldt weight is a unique p^(k+2).
At exponent 3/4 its term is bounded by the term at p of the Mangoldt
series at 3/2, times the k-th power of 2^(-3/4). -/
private lemma tailSummable :
    LSeriesSummable (fun n : ℕ ↦ ((if n.Prime then 0 else vonMangoldt n : ℝ) : ℂ))
      (3 / 4) := by
  let u : Nat.Primes × ℕ → ℕ := fun x ↦ x.1.val ^ (x.2 + 2)
  have hu : Function.Injective u := by
    intro x y he
    have eq : Nat.Primes.prodNatEquiv (x.1, x.2 + 1) =
        Nat.Primes.prodNatEquiv (y.1, y.2 + 1) := Subtype.ext he
    have h := Nat.Primes.prodNatEquiv.injective eq
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change x.2 + 1 = y.2 + 1 at h₂
    exact Prod.ext h₁ (Nat.add_right_cancel h₂)
  rw [LSeriesSummable, ← summable_norm_iff]
  refine (hu.summable_iff (fun n hn ↦ ?_)).mp ?_
  · by_cases hp : n.Prime
    · simp [term, hp]
    have hn' : ¬ IsPrimePow n := by
      intro h
      obtain ⟨⟨p, k⟩, eq⟩ := Nat.Primes.prodNatEquiv.surjective ⟨n, h⟩
      have he : p.val ^ (k + 1) = n := congrArg Subtype.val eq
      cases k with
      | zero => exact hp (by simpa [← he] using p.2)
      | succ k => exact hn ⟨(p, k), he⟩
    simp [term, hp, vonMangoldt_eq_zero_iff.mpr hn']
  · have hs : Summable (fun p : Nat.Primes ↦
        ‖term (fun n ↦ (vonMangoldt n : ℂ)) (3 / 2) p.val‖) :=
      (LSeriesSummable_vonMangoldt (s := 3 / 2) (by norm_num)).norm.subtype Nat.Prime
    let r := ((2 : ℝ) ^ (3 / 4 : ℝ))⁻¹
    have hr : 0 ≤ r := by unfold r; positivity
    have hr' : r < 1 := (inv_lt_one₀ (by positivity : 0 < (2 : ℝ) ^ (3 / 4 : ℝ))).mpr
      (Real.one_lt_rpow (by norm_num) (by norm_num))
    have hg := summable_geometric_of_lt_one hr hr'
    refine (hs.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun k ↦ pow_nonneg hr k)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) ?_
    rintro ⟨p, k⟩
    have hp : (2 : ℝ) ≤ p.val := Nat.ofNat_le_cast.mpr p.2.two_le
    have hp0 : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.2.pos
    have he : ((p.val : ℝ) ^ (k + 2)) ^ (3 / 4 : ℝ) =
        (p.val : ℝ) ^ (3 / 2 : ℝ) * ((p.val : ℝ) ^ (3 / 4 : ℝ)) ^ k := by
      rw [← Real.rpow_natCast_mul hp0.le, ← Real.rpow_mul_natCast hp0.le,
        ← Real.rpow_add hp0, Nat.cast_add, Nat.cast_two]
      ring_nf
    have hnp : ¬ (p.val ^ (k + 2)).Prime := Nat.Prime.not_prime_pow (by omega)
    simp only [Function.comp_apply, u, norm_term_eq, if_neg p.2.ne_zero,
      if_neg (pow_ne_zero (k + 2) p.2.ne_zero), if_neg hnp,
      vonMangoldt_apply_pow (show k + 2 ≠ 0 by omega), Nat.cast_pow,
      show (3 / 4 : ℂ).re = 3 / 4 by norm_num, show (3 / 2 : ℂ).re = 3 / 2 by norm_num, he, r]
    rw [inv_pow, ← div_eq_mul_inv, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp (by norm_num)) k)

set_option maxHeartbeats 0 in
/-- Let M > 0 be a multiple of 4 and A natural. For large W, all k ≥ 2 with M^k ≤ W^A and all U in
[W, W^A], there is a prime p ≡ 1 mod M^k with U ≤ log p ≤ U + W.

Known result: A prime in a long window (weak form of the Siegel-Walfisz theorem). -/
lemma exists_prime_modEq_one_log_mem (M A : ℕ) [NeZero M] (hM : 4 ∣ M) : ∀ᶠ W : ℝ in atTop, ∀ k > 1,
  M ^
  k ≤ W ^ A → ∀ U ∈ Icc W (W ^ A), ∃ p, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧ .log p ∈ Icc U (U + W) := by
  obtain ⟨t, n, C, hC⟩ := tendsto_sqrt_atTop, (hasDerivAt_term · · · |>.differentiableAt),
    tailSummable.norm
  filter_upwards [mem_atTop (C ⊔ 0), t (tendsto_inv_atTop_nhdsGT_zero
    (eventually_mul_norm_deriv_entireL_lt (2 * A) hM)), t (tendsto_exp_mul_div_rpow_atTop (2 *
    A * 2) 4⁻¹ (by simp) (Ioi_mem_atTop (.exp 2))), t (mem_atTop 9)] with W _ h hW g k o hq U hV
  set q := M ^ k; simp_all [← natCast_eq_natCast_iff, rpow_mul, pow_mul]
  have ⟨D, d, p, _⟩ : ∃ D > 0, 0 < W ∧ U * D = 1 := ⟨U⁻¹, by grind [inv_pos]⟩
  let a n : ℂ := @residueClass q 1 n
  let F z := (1 - z * ∑ χ, logDeriv (@entireL q _ χ) (1 + z)) / q.totient
  have e z (h : 0 < z.re) : LSeriesHasSum a (1 + z) (F z / z) := by
    convert (LSeriesHasSum.sum (S := ⊤) fun χ _ ↦ @LSeriesHasSum_mul_vonMangoldt q χ _ _ ?_).smul
      q.totient⁻¹ <;> simp [a, residueClass_eq, h, ite_div]
    field [ne_zero_of_re_pos h]
  have hb {z} (u : ‖z‖ ≤ (√W)⁻¹) : _ ∧ ‖F z‖ ≤ 2 := have h := (h k o · (1 + z) hq (by simpa))
    ⟨(norm_pos_iff.1 <| h · |>.trans_le' (by bound)), by
    grw [norm_div, mul_sum, norm_sub_le, norm_sum_le]; simp [logDeriv, mul_div]
    grw [u, h, div_self_le_one]
    simp [← card_eq_totient_of_hasEnoughRootsOfUnity ℂ, field, mul_two, NeZero.one_le]⟩
  by_contra
  apply (@norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le _ _ _ _ 0 √W⁻¹ U (fun z ↦ (F z - z *
    ∑ n ∈ range ⌈U.exp⌉₊ with .log (n : ℕ) < U, term a (1 + z) n) / (2 - U * z - √W / 4 *
    (1 + √W * z) ^ 2).exp) 0 (by simpa) (DifferentiableOn.diffContOnCl_ball (fun s b ↦
    DifferentiableAt.differentiableWithinAt (by fun_prop (disch := simp_all) [logDeriv])) le_rfl)
    fun z u ↦ ?_).not_gt
  simp [F, field, Real.exp_sub] at *
  grw [hV.2, q.totient_le, M.cast_pow, hq]; grind
  obtain := z.sq_norm_sub_sq_re, z.abs_re_le_norm, sq_sqrt p.le
  simp [div_le_iff₀, exp_pos, -sub_re, sq, abs_le] at *; set E := re _
  obtain ⟨⟨⟩ : ∃ τ ≥ 0, τ ≤ W ∧ 2 - (U + τ) * z.re ≤ E, b : re (F D / D) ≤ 2 * U⟩ :=
    ⟨W / 2 * (1 + √W * z.re), by simp [u, field, E] at *; split_ands <;> nlinarith⟩, by
    grw [re_le_norm, norm_div, (hb _).2] <;> simp [abs_of_pos d, field] <;> nlinarith
  have G := (hasSum_re (e D d)).congr_fun fun n ↦ (re_eq_norm.2 (mod_cast term_nonneg
    (by simp [a, residueClass_nonneg]) _)).symm
  have key (n : ℕ) σ (h : .log n * (σ - z.re) ≤ E) : ‖term a (1 + z) n‖ ≤ E.exp *
      ‖term a (1 + σ) n‖ := by grw [← h]; by_cases n = 0 <;>
    simp [*, ↓cpow_add, cpow_def, field, mul_sub, Real.exp_sub, ← natCast_log]
  obtain ⟨v, x | x⟩ := u ▸ inv_anti₀ (by simp) g, le_or_gt z.re D
  · grw [norm_sub_le, norm_mul, (hb u.le).2, v, norm_sum_le, key, ← mul_sum,
      sum_le_hasSum _ (by simp) G, b] <;> simp at * <;> nlinarith [E.one_le_exp (by nlinarith)]
  grw [← mul_div_cancel₀ (F z) (ne_zero_of_re_pos (d.trans x)), ← mul_sub, norm_mul, v,
    sum_filter, (HasSum.sub (e z (by bound)) (hasSum_sum_of_ne_finset_zero (by grind [Nat.lt_ceil,
    lt_exp_of_log_lt]))).norm_le_of_bounded ((hC.add G).mul_left E.exp) fun n ↦ ?_, b]
  nlinarith [exp_pos E]
  split <;> simp; bound
  by_cases U + W < .log n <;> [grw [key n D (by nlinarith)]; grw [← @norm_term_le a _ _ _
    (by simp [a, indicator]; grind), key n (-4⁻¹) (by nlinarith)]] <;> bound

end RHRed.Powers
