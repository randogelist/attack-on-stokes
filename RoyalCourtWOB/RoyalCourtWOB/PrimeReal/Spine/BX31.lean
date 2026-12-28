import RoyalCourtWOB.PrimeReal.Spine.Core

/-!
BX31. The harmonic weights and uniform cap are rational. CountInputs
isolates the three prime-counting estimates used before the numerical
comparison. The harmonic and finite overlap results do not need them.
-/
namespace RoyalCourtWOB.PrimeReal

open scoped Classical
set_option autoImplicit false
noncomputable section

def Root (r : ℕ) : Prop :=
  2^20 < r ∧ Nat.Prime r ∧ Odd r ∧
    ∀ p : ℕ, Nat.Prime p → Odd p → Nat.minFac (2^p - 1) ≠ r

def harm (j : ℕ) : ℚ := ∑ d ∈ Finset.range j, 1 / ((d : ℚ) + 1)

def hGap (j : ℕ) : ℚ := harm (j*j) - harm j

def weight (r : ℕ) : ℚ := 2^43 * hGap r / (3 * (r : ℚ)^2)

def tailCap (N : ℕ) : ℚ := 2^43 * (harm N + 1) / (3 * (N : ℚ))

theorem harm_step (j : ℕ) : harm (j+1) = harm j + 1 / ((j : ℚ)+1) := by
  unfold harm
  rw [Finset.sum_range_succ]

theorem harm_nonneg (j : ℕ) : 0 ≤ harm j := by
  unfold harm
  exact Finset.sum_nonneg (fun _ _ => by positivity)

theorem harm_mono : Monotone harm := by
  apply monotone_nat_of_le_succ
  intro j
  rw [harm_step]
  exact le_add_of_nonneg_right (by positivity)

theorem harm_upper (j k : ℕ) :
    harm (j+k) - harm j ≤ (k : ℚ) / ((j : ℚ)+1) := by
  unfold harm
  rw [Finset.sum_range_add, add_sub_cancel_left]
  calc
    _ ≤ ∑ _d ∈ Finset.range k, 1 / ((j : ℚ)+1) := by
      refine Finset.sum_le_sum ?_
      intro d _
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      linarith [(show 0 ≤ (d : ℚ) by positivity)]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

theorem harm_lower (j k : ℕ) :
    (k : ℚ) / ((j : ℚ)+k) ≤ harm (j+k) - harm j := by
  unfold harm
  rw [Finset.sum_range_add, add_sub_cancel_left]
  calc
    _ = ∑ _d ∈ Finset.range k, 1 / ((j : ℚ)+k) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum ?_
      intro d hd
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h : d+1 ≤ k := Finset.mem_range.mp hd
      push_cast
      exact_mod_cast (show j+d+1 ≤ j+k by omega)

theorem harm_blocks (j k : ℕ) : harm (j*(k+1)) - harm j ≤ harm k := by
  induction k with
  | zero => simp [harm]
  | succ k ih =>
    have hu := harm_upper (j*(k+1)) j
    have hc : (j : ℚ) / (((j*(k+1) : ℕ) : ℚ)+1) ≤ 1 / ((k : ℚ)+1) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      push_cast
      linarith
    rw [Nat.mul_succ j (k+1), harm_step k]
    linarith only [ih,hu,hc]

theorem hGap_mono : Monotone hGap := by
  apply monotone_nat_of_le_succ
  intro j
  have hl := harm_lower (j*j) (2*j+1)
  have he : j*j+(2*j+1) = (j+1)*(j+1) := by ring
  rw [he] at hl
  have hc : 1 / ((j : ℚ)+1) ≤ ((2*j+1 : ℕ) : ℚ) /
      (((j*j : ℕ) : ℚ) + ((2*j+1 : ℕ) : ℚ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    push_cast
    nlinarith [show 0 ≤ (j : ℚ) by positivity]
  unfold hGap
  linarith only [hl,hc,harm_step j]

theorem hGap_half {j : ℕ} (hj : 2 ≤ j) : 1/2 ≤ hGap j := by
  refine le_trans ?_ (hGap_mono hj)
  have hl := harm_lower 2 2
  norm_num [hGap] at hl ⊢ <;> exact hl

theorem weight_nonneg (j : ℕ) : 0 ≤ weight j := by
  have h : 0 ≤ hGap j := by
    simpa [hGap] using hGap_mono (Nat.zero_le j)
  unfold weight
  positivity

theorem weight_pos {j : ℕ} (hj : 2 ≤ j) : 0 < weight j := by
  have h : 0 < hGap j := lt_of_lt_of_le (by norm_num) (hGap_half hj)
  have hj' : 0 < j := by omega
  unfold weight
  positivity

theorem tailCap_nonneg (N : ℕ) : 0 ≤ tailCap N := by
  have h := harm_nonneg N
  unfold tailCap
  positivity

theorem weight_step {N : ℕ} (hN : 0 < N) :
    weight (N+1) ≤ tailCap N - tailCap (N+1) := by
  have hn : 0 < (N : ℚ) := by exact_mod_cast hN
  have he : tailCap N - tailCap (N+1) =
      2^43 * harm N / (3 * ((N : ℚ)+1)^2) +
      2^43 * (harm N + 1) / (3 * (N : ℚ) * ((N : ℚ)+1)^2) := by
    unfold tailCap
    rw [harm_step]
    push_cast
    field_simp
    <;> ring
  rw [he, weight]
  push_cast
  have h := harm_nonneg N
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (harm_blocks (N+1) N) (by positivity)) (by positivity)

/-- The finite estimate keeps the far endpoint, so it is uniform in
both the block length and the selected subset. -/
theorem BX31_block (E : Set ℕ) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (∑ i ∈ Finset.range k, if N+i+1 ∈ E then weight (N+i+1) else 0) +
      tailCap (N+k) ≤ tailCap N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show N + k.succ = N+k+1 by omega]
    have h := weight_step (N := N+k) (by omega)
    have hw := weight_nonneg (N+k+1)
    split <;> linarith only [ih,h,hw]

/-- Equation (49) for the actual infinite subseries in the real line. -/
theorem BX31_tail (E : Set ℕ) {N : ℕ} (hN : 0 < N) :
    let a : ℕ → ℝ := fun i => if N+i+1 ∈ E then (weight (N+i+1) : ℝ) else 0
    Summable a ∧ 0 ≤ (∑' i, a i) ∧ (∑' i, a i) ≤ (tailCap N : ℝ) := by
  let a : ℕ → ℝ := fun i => if N+i+1 ∈ E then (weight (N+i+1) : ℝ) else 0
  have ha (i : ℕ) : 0 ≤ a i := by
    dsimp [a]
    split
    · exact_mod_cast weight_nonneg (N+i+1)
    · exact le_rfl
  have hb (k : ℕ) : (∑ i ∈ Finset.range k, a i) ≤ (tailCap N : ℝ) := by
    have h := le_trans (le_add_of_nonneg_right (tailCap_nonneg (N+k))) (BX31_block E hN k)
    have hc := (Rat.cast_le (K := ℝ)).mpr h
    refine le_trans (le_of_eq ?_) hc
    push_cast
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hi : N+i+1 ∈ E <;> simp [a, hi]
  exact ⟨summable_of_sum_range_le ha hb, tsum_nonneg ha, Real.tsum_le_of_sum_range_le ha hb⟩

private theorem div_small (a ε : ℚ) (he : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, k ≤ n → a / (n : ℚ) < ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (a / ε))
  have hk0 : 0 < k := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hk
  refine ⟨k,hk0,?_⟩
  intro n hn
  have hn0 : 0 < (n : ℚ) := by exact_mod_cast lt_of_lt_of_le hk0 hn
  have hkn : (k : ℚ) ≤ n := by exact_mod_cast hn
  have hl := (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_right _ _) (hk.trans_le hkn))
  exact (div_lt_iff₀ hn0).mpr (by linarith only [hl])

theorem BX31_cap_small {ε : ℚ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, tailCap n < ε := by
  obtain ⟨k,_,hk⟩ := div_small (2^43 / 3) (ε/2) (by positivity)
  obtain ⟨N,hN,hb⟩ := div_small (2^43 * (harm k + 1) / 3) (ε/2) (by positivity)
  refine ⟨N,?_⟩
  intro n hn
  have hn0 : 0 < (n : ℚ) := by exact_mod_cast lt_of_lt_of_le hN hn
  have hh : harm n ≤ harm k + (n : ℚ) / ((k : ℚ)+1) := by
    linarith only [harm_upper k n, harm_mono (show n ≤ k+n by omega)]
  calc
    tailCap n ≤ 2^43 * (harm k + (n : ℚ) / ((k : ℚ)+1) + 1) / (3 * (n : ℚ)) := by
      unfold tailCap
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (by positivity)
      linarith only [hh]
    _ = (2^43 * (harm k + 1) / 3) / (n : ℚ) + (2^43 / 3) / (((k+1 : ℕ) : ℚ)) := by
      push_cast
      field_simp
      <;> ring
    _ < ε := by linarith only [hb n hn,hk (k+1) (by omega)]

theorem harm_pow_two (k : ℕ) : harm (2^k) ≤ (k : ℚ)+1 := by
  induction k with
  | zero => norm_num [harm]
  | succ k ih =>
    have hu := harm_upper (2^k) (2^k)
    have hc : ((2^k : ℕ) : ℚ) / (((2^k : ℕ) : ℚ)+1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    rw [pow_succ, Nat.mul_two]
    push_cast
    linarith only [hu,hc,ih]

theorem BX31_initial_cap : tailCap (2^50) ≤ 52/384 ∧ (52:ℚ)/384 < 1/4 := by
  refine ⟨?_,by norm_num⟩
  calc
    _ ≤ 2^43 * (((50 : ℕ) : ℚ)+1+1) / (3 * (((2:ℕ)^50 : ℕ) : ℚ)) := by
      unfold tailCap
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (by positivity)
      linarith only [harm_pow_two 50]
    _ = _ := by norm_num

def rootBlock (R : ℕ) : Finset ℕ := (Finset.Ioc R (16*R)).filter Root

def primesThrough (N : ℕ) : ℕ := ((Finset.Icc 2 N).filter Nat.Prime).card

def primeBand (R : ℕ) : ℕ := ((Finset.Ioc (8*R) (16*R)).filter Nat.Prime).card

/-- Inputs for the dyadic block of (50). The first estimate removes
the image of least prime divisors. The last two concern primes only. -/
structure CountInputs (R t : ℕ) : Prop where
  remove : primeBand R ≤ (rootBlock R).card + primesThrough R
  upper : (primesThrough R : ℝ) ≤ Real.sqrt R + 4*(R : ℝ)/t
  central : 16*(R : ℝ) ≤ ((t : ℝ)+5)*(1+4*Real.sqrt R+primeBand R) + 32*(R : ℝ)/3

private theorem dyadic_square {t : ℕ} (ht : 20 ≤ t) :
    (48*(t : ℝ))^2 ≤ (2 : ℝ)^t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have h : (20 : ℝ) ≤ t := by exact_mod_cast ht
    rw [pow_succ (2 : ℝ) t]
    push_cast
    nlinarith only [ih,h,sq_nonneg ((t : ℝ)-20)]

theorem BX31_count {R t : ℕ} (hR : 2^20 ≤ R) (ht : 20 ≤ t) (hd : 2^t ≤ R)
    (h : CountInputs R t) :
    (R : ℝ)/(4*t) - 5*Real.sqrt R - 1 ≤ ((rootBlock R).card : ℝ) ∧
    7*Real.sqrt R - 1 ≤ (R : ℝ)/(4*t) - 5*Real.sqrt R - 1 ∧
    7167 ≤ (rootBlock R).card := by
  have ht' : (20 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t : ℝ) := by linarith
  have hr0 : 0 ≤ (R : ℝ) := by positivity
  have hs := Real.sq_sqrt hr0
  have hs0 := Real.sqrt_nonneg (R : ℝ)
  have hl : 48*(t : ℝ) ≤ Real.sqrt R := by
    have hu : (2 : ℝ)^t ≤ R := by exact_mod_cast hd
    exact Real.le_sqrt_of_sq_le ((dyadic_square ht).trans hu)
  have hl' : 1024 ≤ Real.sqrt R := by
    have hr : (2 : ℝ)^20 ≤ R := by exact_mod_cast hR
    exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) hr)
  have htj : 16*(R : ℝ)/(3*((t : ℝ)+5)) ≤ 1+4*Real.sqrt R+primeBand R := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [h.central]
  have hnum : 4*(R : ℝ)/t + (R : ℝ)/(4*t) ≤ 16*(R : ℝ)/(3*((t : ℝ)+5)) := by
    field_simp
    <;> nlinarith only [hr0, mul_nonneg hr0 (sub_nonneg.mpr ht')]
  have hremove : (primeBand R : ℝ) ≤ ((rootBlock R).card : ℝ) + primesThrough R := by
    exact_mod_cast h.remove
  have hcount : (R : ℝ)/(4*t) - 5*Real.sqrt R - 1 ≤ ((rootBlock R).card : ℝ) := by
    linarith only [htj,hnum,hremove,h.upper]
  have hmargin : 12*Real.sqrt R ≤ (R : ℝ)/(4*t) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right hl hs0, hs]
  refine ⟨hcount,by linarith only [hmargin],?_⟩
  have hf : (7167 : ℝ) ≤ (rootBlock R).card := by
    linarith only [hcount,hmargin,hl']
  exact_mod_cast hf

theorem BX31_initial_mass (s : Finset ℕ) (hsize : 7167 ≤ s.card)
    (hb : ∀ r ∈ s, 2 ≤ r ∧ r ≤ 2^24) :
    1 < ∑ r ∈ s, weight r := by
  have hsize' : (7167 : ℚ) ≤ s.card := by exact_mod_cast hsize
  calc
    (1 : ℚ) < (s.card : ℚ)*(1/192) := by linarith only [hsize']
    _ = ∑ _r ∈ s, (1/192 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum ?_
      intro r hr
      obtain ⟨hl,hu⟩ := hb r hr
      have hr0 : 0 < r := by omega
      have hu' : (r : ℚ) ≤ 2^24 := by exact_mod_cast hu
      unfold weight
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [hGap_half hl,pow_le_pow_left₀ (by positivity) hu' 2]

theorem weight_compare {r q K : ℕ} (hr : 2 ≤ r) (hl : r < q) (hu : q ≤ K*r) :
    weight r ≤ (K : ℚ)^2 * weight q := by
  have hr0 : 0 < r := by omega
  have hq0 : 0 < q := by omega
  have hsq : (q : ℚ)^2 ≤ ((K : ℚ)*r)^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) 2
  refine le_of_mul_le_mul_right ?_ (show (0 : ℚ) < 3*(r : ℚ)^2 by positivity)
  calc
    weight r * (3*(r : ℚ)^2) = 2^43 * hGap r := by
      unfold weight
      rw [div_mul_cancel₀ _ (by positivity)]
    _ ≤ 2^43 * hGap q := mul_le_mul_of_nonneg_left (hGap_mono hl.le) (by positivity)
    _ = weight q * (3*(q : ℚ)^2) := by
      unfold weight
      rw [div_mul_cancel₀ _ (by positivity)]
    _ ≤ weight q * (3*((K : ℚ)*r)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (weight_nonneg q)
    _ = (K : ℚ)^2 * weight q * (3*(r : ℚ)^2) := by ring

/-- Use K = 16 with 7167 roots, or K = 256 with 2^17 roots. -/
theorem BX31_overlap {r K : ℕ} (hr : 2 ≤ r) (hK : 0 < K) (s : Finset ℕ)
    (hsize : 2*K^2 ≤ s.card) (hb : ∀ q ∈ s, r < q ∧ q ≤ K*r) :
    2 * weight r ≤ ∑ q ∈ s, weight q := by
  have hsize' : 2*(K : ℚ)^2 ≤ s.card := by exact_mod_cast hsize
  refine le_of_mul_le_mul_left ?_ (show (0 : ℚ) < (K : ℚ)^2 by positivity)
  calc
    (K : ℚ)^2 * (2 * weight r) = 2*(K : ℚ)^2 * weight r := by ring
    _ ≤ (s.card : ℚ) * weight r := mul_le_mul_of_nonneg_right hsize' (weight_nonneg r)
    _ = ∑ _q ∈ s, weight r := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ q ∈ s, (K : ℚ)^2 * weight q :=
      Finset.sum_le_sum (fun q hq => weight_compare hr (hb q hq).1 (hb q hq).2)
    _ = _ := by rw [Finset.mul_sum]

end
end RoyalCourtWOB.PrimeReal
