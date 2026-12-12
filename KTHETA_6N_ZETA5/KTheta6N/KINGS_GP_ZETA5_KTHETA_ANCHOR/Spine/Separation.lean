import KTheta6N.Spine.Criterion
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # KΘ quantitative separation from integer polynomials

The real input consists of (32), the bound on relative eigenvalues,
and decay at the centre, all for the same integral polynomial.
-/

open Filter

namespace KThetaAnchor.Separation
noncomputable section

abbrev value (P : Polynomial ℤ) (x : ℝ) : ℝ :=
  P.eval₂ (Int.castRingHom ℝ) x

/-- The upstream data used in this module at all sufficiently large orders. -/
def SpectralData (x δ ν : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ (P : Polynomial ℤ) (e : Fin (6*n) → ℝ),
    P.natDegree ≤ 6*n ∧ 0 < value P x ∧
    value P x ≤ Real.exp (-δ * (n : ℝ)^2) ∧
    (∀ i, |e i| ≤ Real.exp (ν * (n : ℝ))) ∧
    ∀ y : ℝ, value P y = value P x * ∏ i, (1 + (y-x) * e i)

def CapGap (x : ℝ) (D : ℕ) : Prop :=
  ∀ᶠ C : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ C → ∀ p : ℤ,
    1 / (C : ℝ)^D < |x - (p : ℝ) / (q : ℝ)|

def MultiplicativeGap (x : ℝ) (d : ℕ) : Prop :=
  ∀ᶠ B : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ B → ∀ p : ℤ,
    1 / (B : ℝ)^d < |(q : ℝ) * x - (p : ℝ)|

theorem productControl {n : ℕ} (e : Fin (6*n) → ℝ) {x y ν : ℝ}
    (he : ∀ i, |e i| ≤ Real.exp (ν * (n : ℝ)))
    (hnear : |x - y| * Real.exp (ν * (n : ℝ)) ≤ 1 / 2) :
    0 < (∏ i, (1 + (y-x) * e i)) ∧
    (∏ i, (1 + (y-x) * e i)) ≤ Real.exp ((6*n : ℕ) : ℝ) := by
  have hbound (i : Fin (6*n)) : |(y-x) * e i| ≤ 1 / 2 := by
    rw [abs_mul, abs_sub_comm y x]
    exact (mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)).trans hnear
  have hpos (i : Fin (6*n)) : 0 < 1 + (y-x) * e i := by
    linarith [(abs_le.mp (hbound i)).1]
  refine ⟨Finset.prod_pos (fun i _ => hpos i), ?_⟩
  calc
    _ ≤ ∏ _i : Fin (6*n), Real.exp 1 := by
      refine Finset.prod_le_prod (fun i _ => (hpos i).le) ?_
      intro i _
      linarith [(abs_le.mp (hbound i)).2, Real.add_one_le_exp 1]
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, mul_one]

private theorem neighbourhood {C D n : ℕ} {x y ν : ℝ}
    (hC : 0 < (C : ℝ))
    (hcut : ν * (n : ℝ) + 1 ≤ (D : ℝ) * Real.log (C : ℝ))
    (hxy : |x-y| ≤ 1 / (C : ℝ)^D) :
    |x-y| * Real.exp (ν * (n : ℝ)) ≤ 1 / 2 := by
  have hscale : 2 * Real.exp (ν * (n : ℝ)) ≤ (C : ℝ)^D := by
    calc
      _ ≤ Real.exp 1 * Real.exp (ν * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
      _ ≤ Real.exp ((D : ℝ) * Real.log (C : ℝ)) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log hC]
  have hmul := mul_le_mul_of_nonneg_left hscale (abs_nonneg (x-y))
  have hclose := (le_div_iff₀ (pow_pos hC D)).mp hxy
  linarith

private theorem scaleControl {n C : ℕ} {δ : ℝ}
    (hC : 0 < (C : ℝ)) (hn : 0 < (n : ℝ))
    (hcut : 6 * Real.log (C : ℝ) + 6 < δ * (n : ℝ)) :
    (C : ℝ)^(6*n) * (Real.exp (-δ * (n : ℝ)^2) *
      Real.exp ((6*n : ℕ) : ℝ)) < 1 := by
  have hpow : (C : ℝ)^(6*n) =
      Real.exp (((6*n : ℕ) : ℝ) * Real.log (C : ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hC]
  rw [hpow, ← Real.exp_add, ← Real.exp_add, Real.exp_lt_one_iff]
  push_cast
  linarith [mul_lt_mul_of_pos_right hcut hn]

/-- At one chosen order the determinant supplies a simultaneous gap. -/
theorem capAt {x δ ν : ℝ} {D C n : ℕ}
    (P : Polynomial ℤ) (e : Fin (6*n) → ℝ)
    (hdeg : P.natDegree ≤ 6*n) (hpos : 0 < value P x)
    (hdec : value P x ≤ Real.exp (-δ * (n : ℝ)^2))
    (he : ∀ i, |e i| ≤ Real.exp (ν * (n : ℝ)))
    (hprod : ∀ y : ℝ, value P y = value P x * ∏ i, (1 + (y-x) * e i))
    (hC : 0 < (C : ℝ)) (hn : 0 < (n : ℝ))
    (hcut : 6 * Real.log (C : ℝ) + 6 < δ * (n : ℝ))
    (hrad : ν * (n : ℝ) + 1 ≤ (D : ℝ) * Real.log (C : ℝ)) :
    ∀ q : ℕ, 0 < q → q ≤ C → ∀ p : ℤ,
      1 / (C : ℝ)^D < |x - (p : ℝ) / (q : ℝ)| := by
  intro q hq hqC p
  by_contra hneg
  let y := (p : ℝ) / (q : ℝ)
  have hclose : |x - y| ≤ 1 / (C : ℝ)^D := le_of_not_gt hneg
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqy : (q : ℝ) * y = (p : ℝ) := by
    dsimp [y]
    rw [mul_comm, div_mul_cancel₀ _ hqR.ne']
  obtain ⟨z, hz⟩ := KTheta6N.integer_scaled_eval₂ P hdeg p q hqy
  have hnear := neighbourhood hC hrad hclose
  obtain ⟨hplus, hupper⟩ := productControl e he hnear
  have hy : 0 < value P y := by
    rw [hprod y]
    exact mul_pos hpos hplus
  have hzpos : (0 : ℝ) < z := by
    rw [← hz]
    exact mul_pos (pow_pos hqR _) hy
  have hone : (1 : ℝ) ≤ z := Int.cast_one_le_of_pos (Int.cast_pos.mp hzpos)
  have hsmall : (z : ℝ) < 1 := by
    rw [← hz]
    change (q : ℝ)^(6*n) * value P y < 1
    refine lt_of_le_of_lt ?_ (scaleControl hC hn hcut)
    refine mul_le_mul (pow_le_pow_left₀ hqR.le (Nat.cast_le.mpr hqC) _) ?_ hy.le
      (pow_pos hC _).le
    rw [hprod y]
    exact mul_le_mul hdec hupper hplus.le (Real.exp_pos _).le
  exact (not_lt_of_ge hone) hsmall

/-- Generic choice of the order ⌈t log C⌉. Both strict margins are used. -/
theorem capGap_of_rates {x δ ν t : ℝ} {D : ℕ}
    (data : SpectralData x δ ν) (hd : 0 < δ) (hv : 0 ≤ ν) (ht : 0 < t)
    (hmargin : 6 < δ*t) (hradius : ν*t < (D : ℝ)) : CapGap x D := by
  unfold SpectralData at data
  unfold CapGap
  obtain ⟨N, hN⟩ := eventually_atTop.1 data
  have hlog : Tendsto (fun C : ℕ => Real.log (C : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge (a : ℝ) (ha : 0 < a) (b : ℝ) :
      ∀ᶠ C : ℕ in atTop, b ≤ a * Real.log (C : ℝ) :=
    (hlog.const_mul_atTop ha).eventually (eventually_ge_atTop b)
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hlarge t ht ((N : ℝ) + 1), hlarge (δ*t - 6) (sub_pos.mpr hmargin) 7,
    hlarge ((D : ℝ) - ν*t) (sub_pos.mpr hradius) (ν + 1)] with C hC hbase hδ hν
  let n := ⌈t * Real.log (C : ℝ)⌉₊
  have hlo : t * Real.log (C : ℝ) ≤ (n : ℝ) := Nat.le_ceil _
  have hnR : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hhi : (n : ℝ) < t * Real.log (C : ℝ) + 1 :=
    Nat.ceil_lt_add_one (show 0 ≤ t * Real.log (C : ℝ) by linarith)
  have hn : (N : ℝ) < n := by linarith
  obtain ⟨P,e,hdeg,hpos,hdec,he,hprod⟩ := hN n (Nat.cast_le.mp hn.le)
  have hCr : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  have hnr : (0 : ℝ) < n := lt_of_le_of_lt hnR hn
  refine capAt P e hdeg hpos hdec he hprod hCr hnr ?_ ?_
  · linarith [mul_le_mul_of_nonneg_left hlo hd.le]
  · linarith [mul_le_mul_of_nonneg_left hhi.le hv]

/-- Apply the cap estimate at max(q,N) for an eventuality threshold N.
This handles all small denominators uniformly, with no minimum over p. -/
theorem multiplicative_of_cap {x : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (gap : CapGap x (d+1)) : MultiplicativeGap x d := by
  unfold CapGap at gap
  unfold MultiplicativeGap
  obtain ⟨N, hN⟩ := eventually_atTop.1 gap
  filter_upwards [eventually_ge_atTop (N^(d+1))] with B hB
  intro q hq hqB p
  let C := max q N
  have hqC : q ≤ C := le_max_left _ _
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hB1 : (1 : ℝ) ≤ B := hq1.trans (Nat.cast_le.mpr hqB)
  have hCR : (0 : ℝ) < C := lt_of_lt_of_le hqR (Nat.cast_le.mpr hqC)
  have haux : (C : ℝ)^(d+1) ≤ (q : ℝ) * (B : ℝ)^d := by
    rcases le_total N q with h | h
    · have hC : C = q := max_eq_left h
      rw [hC, pow_succ, mul_comm _ (q : ℝ)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hqR.le (Nat.cast_le.mpr hqB) _) hqR.le
    · have hC : C = N := max_eq_right h
      rw [hC]
      have hB' : (N : ℝ)^(d+1) ≤ (B : ℝ) := by exact_mod_cast hB
      have hBd : (B : ℝ) ≤ (B : ℝ)^d := by simpa using pow_le_pow_right₀ hB1 hd
      exact (hB'.trans hBd).trans (le_mul_of_one_le_left (by positivity) hq1)
  have hdist := hN C (le_max_right _ _) q hq hqC p
  have hBpos : 0 < (B : ℝ)^d := pow_pos (zero_lt_one.trans_le hB1) _
  calc
    1 / (B : ℝ)^d ≤ (q : ℝ) * (1 / (C : ℝ)^(d+1)) := by
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hBpos (pow_pos hCR _), one_mul]
      exact haux
    _ < (q : ℝ) * |x - (p : ℝ) / (q : ℝ)| := mul_lt_mul_of_pos_left hdist hqR
    _ = _ := by
      have hid : (q : ℝ) * (x - (p : ℝ) / (q : ℝ)) = (q : ℝ) * x - (p : ℝ) := by
        rw [mul_sub, mul_comm (q : ℝ) ((p : ℝ) / (q : ℝ)), div_mul_cancel₀ _ hqR.ne']
      rw [← hid, abs_mul, abs_of_pos hqR]

theorem irrational_of_cap {x : ℝ} {D : ℕ} (gap : CapGap x D) : Irrational x := by
  by_contra h
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational h
  unfold CapGap at gap
  obtain ⟨C, hC, hden⟩ := (gap.and (eventually_ge_atTop r.den)).exists
  have hbad := hC r.den r.den_pos hden r.num
  rw [hr, Rat.cast_def, sub_self, abs_zero] at hbad
  exact (not_lt_of_ge (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg C) D))) hbad

/-- BX02, BX18, BX24 and BX30 share a single arithmetic argument. -/
theorem separation {x δ ν t : ℝ} {d : ℕ}
    (data : SpectralData x δ ν) (hd : 0 < δ) (hv : 0 ≤ ν) (ht : 0 < t)
    (hmargin : 6 < δ*t) (hradius : ν*t < ((d+1 : ℕ) : ℝ)) (hpos : 1 ≤ d) :
    CapGap x (d+1) ∧ MultiplicativeGap x d ∧ Irrational x := by
  have hcap := capGap_of_rates data hd hv ht hmargin hradius
  exact ⟨hcap, multiplicative_of_cap hpos hcap, irrational_of_cap hcap⟩

theorem bx30 {x : ℝ} (h : SpectralData x (151/125) (5628/100)) :
    CapGap x 280 ∧ MultiplicativeGap x 279 ∧ Irrational x := by
  exact separation (d := 279) (t := 4967/1000) h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem bx24Poisson {x : ℝ} (h : SpectralData x (151/125) (56972/1000)) :
    CapGap x 283 ∧ MultiplicativeGap x 282 ∧ Irrational x := by
  exact separation (d := 282) (t := 4967/1000) h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem bx24 {x : ℝ} (h : SpectralData x (151/125) (1674/25)) :
    CapGap x 333 ∧ MultiplicativeGap x 332 ∧ Irrational x := by
  exact separation (d := 332) (t := 4967/1000) h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem bx18 {x : ℝ} (h : SpectralData x (17881/15000) (1674/25)) :
    CapGap x 338 ∧ MultiplicativeGap x 337 ∧ Irrational x := by
  exact separation (d := 337) (t := 126/25) h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem bx02 {x : ℝ} (h : SpectralData x (3409/3750) (1674/25)) :
    CapGap x 442 ∧ MultiplicativeGap x 441 ∧ Irrational x := by
  exact separation (d := 441) (t := 13201/2000) h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Strictly interior rates suffice when (as in §§3,18) decay is stated
by a limsup. The 1/100000 losses are absorbed by the same orders. -/
theorem bx02Interior {x : ℝ} (h : ∀ δ : ℝ, 0 < δ → δ < 3409/3750 →
    SpectralData x δ (1674/25)) :
    CapGap x 442 ∧ MultiplicativeGap x 441 ∧ Irrational x := by
  exact separation (d := 441) (t := 13201/2000)
    (h (3409/3750 - 1/100000) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem bx18Interior {x : ℝ} (h : ∀ δ : ℝ, 0 < δ → δ < 17881/15000 →
    SpectralData x δ (1674/25)) :
    CapGap x 338 ∧ MultiplicativeGap x 337 ∧ Irrational x := by
  exact separation (d := 337) (t := 126/25)
    (h (17881/15000 - 1/100000) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end
end KThetaAnchor.Separation
