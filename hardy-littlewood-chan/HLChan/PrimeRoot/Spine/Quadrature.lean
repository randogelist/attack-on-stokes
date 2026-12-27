import HLChan.PrimeRoot.Spine.Sparse

/-!
Right-endpoint sampling for positive shifts. Quantify the integer approximation
of the reference count independently of the singular-series tail estimate.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

def countDensity (D : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ d ∈ D, (1 / Real.log ((n + d : ℕ) : ℝ))

def densitySum (D : Finset ℕ) (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x, countDensity D n

def tickDensity (t : ℕ) (D : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ d ∈ D, ((inverseTick t (n + d) : ℝ) / (t : ℝ))

def tickIntegral (t : ℕ) (D : Finset ℕ) : ℝ :=
  (t : ℝ) * ∑ r ∈ Finset.Icc 1 t, tickDensity t D (r * t)

def tickEuler (k t : ℕ) (D : Finset ℕ) : ℝ :=
  ((∏ p ∈ smallPrimes t, ((p - occupied D p) * p ^ (k - 1)) : ℕ) : ℝ) /
    ((∏ p ∈ smallPrimes t, (p - 1) ^ k : ℕ) : ℝ)

private theorem half_log_le {q : ℕ} (hq : 2 ≤ q) :
    (1 : ℝ) / 2 ≤ Real.log (q : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_one] at h
  have he : (2 : ℝ) ≤ q := by exact_mod_cast hq
  exact le_trans (by linarith only [h] : (1 : ℝ) / 2 ≤ Real.log 2)
    (Real.log_le_log (by norm_num) he)

private theorem recip_bounds {q : ℕ} (hq : 2 ≤ q) :
    0 ≤ (1 : ℝ) / Real.log (q : ℝ) ∧ (1 : ℝ) / Real.log (q : ℝ) ≤ 2 := by
  have h := half_log_le hq
  have hp : 0 < Real.log (q : ℝ) := by linarith only [h]
  exact ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith only [h])⟩

variable {D : Finset ℕ} {n m k t : ℕ}

theorem countDensity_bounds (hD : ∀ d ∈ D, 1 ≤ d) (hn : 1 ≤ n) :
    0 ≤ countDensity D n ∧ countDensity D n ≤ (2 : ℝ) ^ D.card := by
  have hq (d : ℕ) (hd : d ∈ D) := recip_bounds (Nat.add_le_add hn (hD d hd))
  unfold countDensity
  refine ⟨Finset.prod_nonneg (fun d hd => (hq d hd).1), ?_⟩
  calc
    _ ≤ ∏ _d ∈ D, (2 : ℝ) :=
      Finset.prod_le_prod (fun d hd => (hq d hd).1) (fun d hd => (hq d hd).2)
    _ = _ := by rw [Finset.prod_const]

theorem countDensity_antitone (hD : ∀ d ∈ D, 1 ≤ d) (hn : 1 ≤ n) (hnm : n ≤ m) :
    countDensity D m ≤ countDensity D n := by
  unfold countDensity
  refine Finset.prod_le_prod ?_ ?_
  · intro d hd
    exact (recip_bounds (Nat.add_le_add (hn.trans hnm) (hD d hd))).1
  · intro d hd
    have hl := half_log_le (Nat.add_le_add hn (hD d hd))
    have hpos : 0 < ((n + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + d by omega)
    exact div_le_div_of_nonneg_left zero_le_one (by linarith only [hl])
      (Real.log_le_log hpos (by exact_mod_cast Nat.add_le_add_right hnm d))

theorem densitySum_bounds (hD : ∀ d ∈ D, 1 ≤ d) (x : ℕ) :
    0 ≤ densitySum D x ∧ densitySum D x ≤ (x : ℝ) * (2 : ℝ) ^ D.card := by
  have h (n : ℕ) (hn : n ∈ Finset.Icc 1 x) :=
    countDensity_bounds hD (Finset.mem_Icc.mp hn).1
  unfold densitySum
  refine ⟨Finset.sum_nonneg (fun n hn => (h n hn).1), ?_⟩
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 x, (2 : ℝ) ^ D.card :=
      Finset.sum_le_sum (fun n hn => (h n hn).2)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, show (Finset.Icc 1 x).card = x by
      simp [Nat.card_Icc]]

theorem densitySum_lower (hD : ∀ d ∈ D, 1 ≤ d) {x Y : ℕ}
    (hY : ∀ d ∈ D, x + d ≤ Y) (hY2 : 2 ≤ Y) :
    (x : ℝ) * (1 / Real.log (Y : ℝ)) ^ D.card ≤ densitySum D x := by
  calc
    _ = ∑ _n ∈ Finset.Icc 1 x, (1 / Real.log (Y : ℝ)) ^ D.card := by
      rw [Finset.sum_const, nsmul_eq_mul, show (Finset.Icc 1 x).card = x by
        simp [Nat.card_Icc]]
    _ ≤ _ := by
      unfold densitySum
      refine Finset.sum_le_sum ?_
      intro n hn
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
      rw [← Finset.prod_const]
      unfold countDensity
      refine Finset.prod_le_prod (fun _ _ => (recip_bounds hY2).1) ?_
      intro d hd
      have h := half_log_le (Nat.add_le_add hl (hD d hd))
      have hp : 0 < ((n + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + d by omega)
      have he : n + d ≤ Y := (Nat.add_le_add_right hu d).trans (hY d hd)
      exact div_le_div_of_nonneg_left zero_le_one (by linarith only [h])
        (Real.log_le_log hp (by exact_mod_cast he))

private theorem prefix_range (g : ℕ → ℝ) (x : ℕ) :
    (∑ n ∈ Finset.Icc 1 x, g n) = ∑ n ∈ Finset.range x, g (n + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun n _ => by rw [Nat.add_comm 1 n]

/-- At the left boundary of the first block use g(1) instead of g(0). -/
private theorem right_blocks (g : ℕ → ℝ)
    (hg : ∀ a b : ℕ, 1 ≤ a → a ≤ b → g b ≤ g a) (ht : 1 ≤ t) (u : ℕ) :
    let E := (∑ i ∈ Finset.range (u * t), g (i + 1)) -
      (t : ℝ) * ∑ r ∈ Finset.range u, g ((r + 1) * t)
    0 ≤ E ∧ E ≤ (t : ℝ) * (g 1 - g (max 1 (u * t))) := by
  dsimp only
  induction u with
  | zero => simp
  | succ u ih =>
    have hleft : (∑ i ∈ Finset.range t, g (u * t + i + 1)) ≤
        (t : ℝ) * g (max 1 (u * t)) := by
      calc
        _ ≤ ∑ _i ∈ Finset.range t, g (max 1 (u * t)) :=
          Finset.sum_le_sum (fun i _ => hg _ _ (by omega) (by omega))
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hright : (t : ℝ) * g (u * t + t) ≤
        ∑ i ∈ Finset.range t, g (u * t + i + 1) := by
      calc
        _ = ∑ _i ∈ Finset.range t, g (u * t + t) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := by
          refine Finset.sum_le_sum ?_
          intro i hi
          have hlt := Finset.mem_range.mp hi
          exact hg _ _ (by omega) (by omega)
    rw [Nat.succ_mul, max_eq_right (show 1 ≤ u * t + t by omega),
      Finset.sum_range_add, Finset.sum_range_succ,
      show (u + 1) * t = u * t + t by ring]
    constructor <;> linarith only [ih.1, ih.2, hleft, hright]

/-- The endpoint rule (255) applies to moving positive shifts. -/
theorem density_quadrature (ht : 1 ≤ t) (hD : ∀ d ∈ D, 1 ≤ d) :
    let E := densitySum D (t ^ 2) -
      (t : ℝ) * ∑ r ∈ Finset.Icc 1 t, countDensity D (r * t)
    0 ≤ E ∧ E ≤ (t : ℝ) * (countDensity D 1 - countDensity D (t ^ 2)) := by
  have h := right_blocks (countDensity D) (fun _ _ => countDensity_antitone hD) ht t
  dsimp only at h ⊢
  rw [max_eq_right (show 1 ≤ t * t from Nat.mul_le_mul ht ht)] at h
  rw [densitySum, pow_two, prefix_range, prefix_range]
  exact h

private theorem tick_entry (ht : 1 ≤ t) {q : ℕ} (hq : 2 ≤ q) :
    0 ≤ (inverseTick t q : ℝ) / t ∧
    (inverseTick t q : ℝ) / t ≤ 1 / Real.log (q : ℝ) ∧
    1 / Real.log (q : ℝ) ≤ 2 ∧
    1 / Real.log (q : ℝ) - (inverseTick t q : ℝ) / t ≤
      (3 + 2 * Real.log (t : ℝ)) / t := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have he : 1 / Real.log (q : ℝ) - (inverseTick t q : ℝ) / t =
      ((t : ℝ) / Real.log (q : ℝ) - (inverseTick t q : ℝ)) / t := by
    have hl := half_log_le hq
    have hp : 0 < Real.log (q : ℝ) := by linarith only [hl]
    field_simp
    <;> ring
  have h := inverseTick_bounds ht hq
  refine ⟨by positivity, sub_nonneg.mp ?_, (recip_bounds hq).2, ?_⟩
  · rw [he]
    exact div_nonneg h.1 ht'.le
  · rw [he]
    exact div_le_div_of_nonneg_right h.2 ht'.le

theorem tickDensity_error (ht : 1 ≤ t) (hD : ∀ d ∈ D, 1 ≤ d) (hn : 1 ≤ n) :
    0 ≤ countDensity D n - tickDensity t D n ∧
    countDensity D n - tickDensity t D n ≤
      (D.card : ℝ) * 2 ^ D.card * ((3 + 2 * Real.log (t : ℝ)) / t) := by
  have h (d : ℕ) (hd : d ∈ D) := tick_entry ht (Nat.add_le_add hn (hD d hd))
  have hl : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht)
  unfold countDensity tickDensity
  constructor
  · exact sub_nonneg.mpr (Finset.prod_le_prod
      (fun d hd => (h d hd).1) (fun d hd => (h d hd).2.1))
  · exact (le_abs_self _).trans (Composite194.prod_error
      (by norm_num : (1 : ℝ) ≤ 2) (by positivity)
      (fun d => 1 / Real.log ((n + d : ℕ) : ℝ))
      (fun d => (inverseTick t (n + d) : ℝ) / t) D h)

/-- The integer samples underestimate the sum of the reciprocal-log products.
The bound is linear in t up to the factor 1 + k (3 + 2 log t). -/
theorem tickIntegral_error (ht : 1 ≤ t) (hD : ∀ d ∈ D, 1 ≤ d) :
    0 ≤ densitySum D (t ^ 2) - tickIntegral t D ∧
    densitySum D (t ^ 2) - tickIntegral t D ≤
      (t : ℝ) * 2 ^ D.card * (1 + (D.card : ℝ) * (3 + 2 * Real.log (t : ℝ))) := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  let δ := (D.card : ℝ) * 2 ^ D.card * ((3 + 2 * Real.log (t : ℝ)) / t)
  let e (r : ℕ) := countDensity D (r * t) - tickDensity t D (r * t)
  have he (r : ℕ) (hr : r ∈ Finset.Icc 1 t) : 0 ≤ e r ∧ e r ≤ δ :=
    tickDensity_error ht hD (Nat.mul_le_mul (Finset.mem_Icc.mp hr).1 ht)
  have hlo : 0 ≤ ∑ r ∈ Finset.Icc 1 t, e r :=
    Finset.sum_nonneg fun r hr => (he r hr).1
  have hhi : (∑ r ∈ Finset.Icc 1 t, e r) ≤ (t : ℝ) * δ := by
    calc
      _ ≤ ∑ _r ∈ Finset.Icc 1 t, δ := Finset.sum_le_sum fun r hr => (he r hr).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, show (Finset.Icc 1 t).card = t by
        simp [Nat.card_Icc]]
  have hsplit : densitySum D (t ^ 2) - tickIntegral t D =
      (densitySum D (t ^ 2) - (t : ℝ) * ∑ r ∈ Finset.Icc 1 t, countDensity D (r * t)) +
        (t : ℝ) * ∑ r ∈ Finset.Icc 1 t, e r := by
    unfold tickIntegral e
    rw [Finset.sum_sub_distrib]
    ring
  obtain ⟨hpos, hu⟩ := density_quadrature ht hD
  have hb : countDensity D 1 - countDensity D (t ^ 2) ≤ (2 : ℝ) ^ D.card :=
    (sub_le_self _ (countDensity_bounds hD (by nlinarith : 1 ≤ t ^ 2)).1).trans
      (countDensity_bounds hD le_rfl).2
  rw [hsplit]
  refine ⟨add_nonneg hpos (mul_nonneg ht'.le hlo), ?_⟩
  refine (add_le_add (hu.trans (mul_le_mul_of_nonneg_left hb ht'.le))
    (mul_le_mul_of_nonneg_left hhi ht'.le)).trans_eq ?_
  unfold δ
  field_simp
  <;> ring

private theorem floor_ratio {a b : ℕ} (hb : 0 < b) :
    0 ≤ (a : ℝ) / b - ((a / b : ℕ) : ℝ) ∧
    (a : ℝ) / b - ((a / b : ℕ) : ℝ) ≤ 1 := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hlo : a / b * b ≤ a := Nat.div_mul_le_self a b
  have hhi : a < (a / b + 1) * b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  constructor
  · rw [sub_nonneg, le_div_iff₀ hb']
    exact_mod_cast hlo
  · rw [sub_le_iff_le_add, div_le_iff₀ hb', add_comm (1 : ℝ)]
    exact_mod_cast hhi.le

theorem tickEuler_round (k : ℕ) (ht : 1 ≤ t) (D : Finset ℕ) :
    0 ≤ tickEuler k t D - (localTicks k t D : ℝ) / t ∧
    tickEuler k t D - (localTicks k t D : ℝ) / t ≤ 1 / t := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  let a := ∏ p ∈ smallPrimes t, ((p - occupied D p) * p ^ (k - 1))
  let b := ∏ p ∈ smallPrimes t, (p - 1) ^ k
  have hb : 0 < b := by
    refine Finset.prod_pos ?_
    intro p hp
    have hl := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    exact pow_pos (by omega) _
  have he : tickEuler k t D - (localTicks k t D : ℝ) / t =
      (((t * a : ℕ) : ℝ) / b - ((t * a / b : ℕ) : ℝ)) / t := by
    change (a : ℝ) / b - ((t * a / b : ℕ) : ℝ) / t = _
    rw [Nat.cast_mul]
    have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
    field_simp
    <;> ring
  have h := floor_ratio (a := t * a) hb
  rw [he]
  exact ⟨div_nonneg h.1 ht'.le, div_le_div_of_nonneg_right h.2 ht'.le⟩

theorem referenceCount_round (ht : 1 ≤ t) (hk : D.card = k) :
    0 ≤ (localTicks k t D : ℝ) / t * tickIntegral t D - (referenceCount k t D : ℝ) ∧
    (localTicks k t D : ℝ) / t * tickIntegral t D - (referenceCount k t D : ℝ) ≤ 1 := by
  let a := localTicks k t D * ∑ r ∈ Finset.Icc 1 t,
    ∏ d ∈ D, inverseTick t (r * t + d)
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have he : (localTicks k t D : ℝ) / t * tickIntegral t D = (a : ℝ) / ((t ^ k : ℕ) : ℝ) := by
    unfold tickIntegral tickDensity a
    simp only [Finset.prod_div_distrib, Finset.prod_const, hk, ← Finset.sum_div,
      Nat.cast_mul, Nat.cast_sum, Nat.cast_prod, Nat.cast_pow]
    field_simp
    <;> ring
  rw [he]
  exact floor_ratio (a := a) (pow_pos ht k)

/-- Full finite reference-count error. S is arbitrary. Substitution of the
singular series leaves its Euler tail explicitly visible in the last term. -/
theorem referenceCount_error (ht : 1 ≤ t) (hD : ∀ d ∈ D, 1 ≤ d) (hk : D.card = k)
    (S : ℝ) :
    |(referenceCount k t D : ℝ) - S * densitySum D (t ^ 2)| ≤
      1 + (t : ℝ) * 2 ^ k +
      tickEuler k t D * ((t : ℝ) * 2 ^ k * (1 + (k : ℝ) * (3 + 2 * Real.log (t : ℝ)))) +
      |tickEuler k t D - S| * ((t : ℝ) ^ 2 * 2 ^ k) := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hL : 0 ≤ tickEuler k t D := by unfold tickEuler; positivity
  have hT : 0 ≤ tickIntegral t D := by
    unfold tickIntegral tickDensity
    exact mul_nonneg ht'.le (Finset.sum_nonneg fun _ _ =>
      Finset.prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) ht'.le)
  have hI := densitySum_bounds hD (t ^ 2)
  rw [Nat.cast_pow, hk] at hI
  have hsamp := tickIntegral_error ht hD
  rw [hk] at hsamp
  have hTle := (sub_nonneg.mp hsamp.1).trans hI.2
  have hloc := tickEuler_round k ht D
  have hround := referenceCount_round ht hk
  have hb : 0 ≤ tickEuler k t D * densitySum D (t ^ 2) - (referenceCount k t D : ℝ) := by
    linarith only [mul_nonneg hL hsamp.1, mul_nonneg hloc.1 hT, hround.1]
  have hel : (tickEuler k t D - (localTicks k t D : ℝ) / t) * tickIntegral t D ≤
      (t : ℝ) * 2 ^ k := by
    refine (mul_le_mul hloc.2 hTle hT (by positivity)).trans_eq ?_
    field_simp
    <;> ring
  have hmain : tickEuler k t D * densitySum D (t ^ 2) - (referenceCount k t D : ℝ) ≤
      1 + (t : ℝ) * 2 ^ k + tickEuler k t D *
        ((t : ℝ) * 2 ^ k * (1 + (k : ℝ) * (3 + 2 * Real.log (t : ℝ)))) := by
    linarith only [mul_le_mul_of_nonneg_left hsamp.2 hL, hel, hround.2]
  rw [show (referenceCount k t D : ℝ) - S * densitySum D (t ^ 2) =
      -(tickEuler k t D * densitySum D (t ^ 2) - (referenceCount k t D : ℝ)) +
        (tickEuler k t D - S) * densitySum D (t ^ 2) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rwa [abs_neg, abs_of_nonneg hb]
  · rw [abs_mul, abs_of_nonneg hI.1]
    exact mul_le_mul_of_nonneg_left hI.2 (abs_nonneg _)

/-- The outer division in the integer score loses less than one unit. -/
theorem score_round (k t : ℕ) (D : Finset ℕ) :
    |(score k t D : ℝ) -
        (t : ℝ) ^ 2 * (trimmedCount t D : ℝ) / ((max 1 (referenceCount k t D) : ℕ) : ℝ)| ≤
      1 := by
  have h := floor_ratio (a := t ^ 2 * trimmedCount t D)
    (show 0 < max 1 (referenceCount k t D) by omega)
  rw [Nat.cast_mul, Nat.cast_pow] at h
  rw [score, abs_sub_comm, abs_of_nonneg h.1]
  exact h.2

/-- Perturbing both numerator and denominator, with a common lower bound. -/
theorem count_ratio_error {X A N R F B : ℝ} (hX : 0 ≤ X) (hN : 0 ≤ N)
    (hB : 0 < B) (hR : B ≤ R) (hF : B ≤ F) :
    |X * A / R - X * N / F| ≤
      X * |A - N| / B + X * N * |R - F| / B ^ 2 := by
  have hr := lt_of_lt_of_le hB hR
  have hf := lt_of_lt_of_le hB hF
  have he : X * A / R - X * N / F =
      X * (A - N) / R + X * N * (F - R) / (R * F) := by
    field_simp
    <;> ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_mul, abs_of_nonneg hX, abs_of_pos hr]
    exact div_le_div_of_nonneg_left (mul_nonneg hX (abs_nonneg _)) hB hR
  · rw [abs_div, abs_mul, abs_of_nonneg (mul_nonneg hX hN),
      abs_of_pos (mul_pos hr hf), abs_sub_comm F R, pow_two]
    exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hX hN) (abs_nonneg _))
      (mul_pos hB hB) (mul_le_mul hR hF hB.le hr.le)

/-- Finite form of (257). N is the original count, F its full reference. -/
theorem score_error (k t : ℕ) (D : Finset ℕ) {N F B : ℝ} (hN : 0 ≤ N)
    (hB : 0 < B) (hR : B ≤ (referenceCount k t D : ℝ)) (hF : B ≤ F) :
    |(score k t D : ℝ) - (t : ℝ) ^ 2 * N / F| ≤
      1 + (t : ℝ) ^ 2 * |(trimmedCount t D : ℝ) - N| / B +
        (t : ℝ) ^ 2 * N * |(referenceCount k t D : ℝ) - F| / B ^ 2 := by
  have hr : 0 < referenceCount k t D := by exact_mod_cast lt_of_lt_of_le hB hR
  have hs := score_round k t D
  rw [max_eq_right (show 1 ≤ referenceCount k t D from hr)] at hs
  have he := count_ratio_error (A := (trimmedCount t D : ℝ))
    (sq_nonneg (t : ℝ)) hN hB hR hF
  let z := (t : ℝ) ^ 2 * (trimmedCount t D : ℝ) / (referenceCount k t D : ℝ)
  rw [add_assoc, show (score k t D : ℝ) - (t : ℝ) ^ 2 * N / F =
    ((score k t D : ℝ) - z) + (z - (t : ℝ) ^ 2 * N / F) by ring]
  exact (abs_add_le _ _).trans (add_le_add hs he)

end MasterPackage.HardyLittlewood.PrimeRoot
