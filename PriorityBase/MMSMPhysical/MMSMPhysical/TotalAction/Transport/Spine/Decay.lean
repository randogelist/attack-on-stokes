import MMSMPhysical.TotalAction.Realize.Spine.Horizon
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
BX39, (89)–(93). The two differential estimates concern a fixed physical
strip. The improved lowest-cutoff estimate holds at its right endpoint
and is used only after the induction on the higher cutoffs.
-/
noncomputable section
open Set Filter Topology
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05
open Dyadic

variable {d j : ℕ} {ν E T k R : ℝ}

/-- (78) with the full product of the two neighboring high masses. -/
def Fast (p : Strip d ν E T k R) : Prop :=
  ∀ j r, r ∈ Ioo (0 : ℝ) T →
    p.dY (j+1) r / 2 + ν * frequency k (j+1) ^ 2 * p.Y (j+1) r ≤
      1 / 2 * frequency k (j+1) * envelope d k E (fun i => p.Y i r) j *
        Real.sqrt (p.Y (j+1) r * p.Y j r)

/-- The lowest-cutoff estimate before applying the comparison lemma. -/
def BaseRate (p : Strip d ν E T k R) : Prop :=
  ∀ r, r ∈ Ioo (0 : ℝ) T →
    p.dY 0 r / 2 + ν * k ^ 2 * p.Y 0 r ≤ epsilon d * ν * k ^ 2 * E

def beta (d : ℕ) : ℝ := 7 * ratio d / 12

lemma beta_pos (d : ℕ) : 0 < beta d := by
  have hr := ratio_pos d
  unfold beta
  positivity

lemma beta_budget (d i : ℕ) (he : 0 ≤ E) : E * beta d ^ i ≤ budget d E i := by
  have hb : beta d ≤ ratio d := by
    unfold beta
    linarith only [ratio_pos d]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (beta_pos d).le hb i) he

/-- With the old masses bounded, the forcing costs ρ/12 of the previous
budget. Nesting suffices for the estimate of the new mass in the root. -/
private lemma rate_step {q y z B M dy : ℝ}
    (hv : 0 < ν) (hq : 0 < q) (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ B)
    (hm : M ≤ ratio d / 2 / 3 * ν * q)
    (hf : dy / 2 + ν * q ^ 2 * y ≤ 1 / 2 * q * M * Real.sqrt (y * z)) :
    dy + 2 * ν * q ^ 2 * y ≤ 2 * ν * q ^ 2 * (ratio d / 12 * B) := by
  have hr := ratio_pos d
  have hs : Real.sqrt (y * z) ≤ B := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(hy.trans hyz).trans hz, ?_⟩
    rw [sq]
    exact mul_le_mul (hyz.trans hz) hz (hy.trans hyz) ((hy.trans hyz).trans hz)
  have h := hf.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hm (show 0 ≤ 1 / 2 * q by positivity))
    hs (Real.sqrt_nonneg _) (by positivity))
  linarith only [h]

private lemma wait_physical (hd : 1 ≤ d) (hv : 0 < ν) (ht : 0 < T)
    (hscale : k ^ 2 * T = scale d ν) {r : ℝ} (hr : T * delay (j+1) ≤ r) :
    Real.exp (-(2 * ν * frequency k (j+1) ^ 2 * (r - T * delay j))) ≤ ratio d / 2 := by
  have hs : delay (j+1) ≤ r / T := (le_div_iff₀ ht).mpr (by rwa [mul_comm])
  have h := wait_bound d j (r / T) hs
  rw [cooling_eq, damping_eq hd hv hscale] at h
  have hmul : 2 * ν * T * frequency k (j+1) ^ 2 * (r / T - delay j) =
      2 * ν * frequency k (j+1) ^ 2 * (r - T * delay j) := by
    field_simp <;> ring
  rwa [hmul] at h

/-- (89). The clocks are physical, with the same k fixed on all of [0,T].
The proof uses the estimates at all previous levels over their own intervals. -/
theorem delayed (p : Strip d ν E T k R) (hd : 3 ≤ d) (hv : 0 < ν)
    (he : 0 ≤ E) (ht : 0 < T) (hk : 0 < k) (hscale : k ^ 2 * T = scale d ν)
    (hel : Eligible d ν E T) (hf : Fast p) (n : ℕ) :
    ∀ r ∈ Icc (T * delay n) T, p.Y n r ≤ E * beta d ^ n := by
  have hd1 : 1 ≤ d := by omega
  have hsmall : k ^ (((d : ℝ) - 2) / 2) * Real.sqrt E ≤ epsilon d * ν := by
    unfold Eligible radius at hel
    rwa [← (eq_div_iff ht.ne').mpr hscale, Real.sqrt_sq hk.le] at hel
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simpa [delay] using p.energy
    | succ j =>
      intro r hr
      have hleft := scaled_closed ht (delay_range j)
      have hlt : T * delay j < r := by
        have hinc : delay j < delay (j+1) := by
          apply sub_pos.mp
          rw [delay_increment]
          positivity
        exact (mul_lt_mul_of_pos_left hinc ht).trans_le hr.1
      have hist (i : ℕ) (hi : i ≤ j) (s : ℝ) (hs : s ∈ Icc (T * delay j) T) :
          p.Y i s ≤ E * beta d ^ i :=
        ih i (Nat.lt_succ_of_le hi) s
          ⟨(mul_le_mul_of_nonneg_left (delay_mono hi) ht.le).trans hs.1, hs.2⟩
      have h0 := (p.masks j _ hleft).trans (hist j le_rfl _ ⟨le_rfl, hleft.2⟩)
      have hm : 0 ≤ E * beta d ^ j := mul_nonneg he (pow_nonneg (beta_pos d).le _)
      have hsub : Ioo (T * delay j) r ⊆ Ioo (0 : ℝ) T :=
        fun _ hs => ⟨hleft.1.trans_lt hs.1, hs.2.trans_le hr.2⟩
      have hrate (s : ℝ) (hs : s ∈ Ioo (T * delay j) r) :
          p.dY (j+1) s + 2 * ν * frequency k (j+1) ^ 2 * p.Y (j+1) s ≤
            2 * ν * frequency k (j+1) ^ 2 * (ratio d / 12 * (E * beta d ^ j)) := by
        have hs' : s ∈ Icc (0 : ℝ) T := ⟨(hsub hs).1.le, (hsub hs).2.le⟩
        have hs'' : s ∈ Icc (T * delay j) T := ⟨hs.1.le, hs'.2⟩
        have henv := envelope_share (j := j) (Y := fun i => p.Y i s) hd1 hv hk hsmall
          (fun i hi => (hist i hi s hs'').trans (beta_budget d i he))
        exact rate_step hv (frequency_pos hk _) (p.nn _ _ hs') (p.masks j _ hs')
          (hist j le_rfl s hs'') henv (hf j s (hsub hs))
      have hη : 0 ≤ ratio d / 12 := div_nonneg (ratio_pos d).le (by norm_num)
      have h := damped (y := p.Y (j+1)) (dy := p.dY (j+1))
        (L := 2 * ν * frequency k (j+1) ^ 2) hlt hη hm h0
        ((p.con (j+1)).mono fun _ hs => ⟨hleft.1.trans hs.1, hs.2.trans hr.2⟩)
        (fun s hs => p.diff (j+1) s (hsub hs)) hrate
      have hw := wait_physical (j := j) hd1 hv ht hscale hr.1
      refine h.trans ((mul_le_mul_of_nonneg_right
        (add_le_add hw (le_refl (ratio d / 12))) hm).trans_eq ?_)
      rw [pow_succ (beta d) j]
      unfold beta
      ring

private lemma base_exp (hd : 3 ≤ d) (hv : 0 < ν) (hscale : k ^ 2 * T = scale d ν) :
    Real.exp (-(2 * ν * k ^ 2 * T)) ≤ 2 / 5 := by
  have h3 : 3 * (2 * ν * k ^ 2 * T) = ((d : ℝ) + 1) * Real.log 2 := by
    calc
      _ = 6 * ν * (k ^ 2 * T) := by ring
      _ = _ := by rw [hscale, scale]; field_simp <;> ring
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : Real.exp (-(2 * ν * k ^ 2 * T)) ^ 3 ≤ 1 / 16 := by
    calc
      _ = Real.exp (-(3 * (2 * ν * k ^ 2 * T))) := by
        rw [← Real.exp_nat_mul, mul_neg] <;> norm_num
      _ ≤ Real.exp (-(((4 : ℕ) : ℝ) * Real.log 2)) := by
        rw [h3]
        apply Real.exp_le_exp.mpr
        apply neg_le_neg
        exact mul_le_mul_of_nonneg_right (by push_cast; linarith only [hd'])
          (Real.log_nonneg (by norm_num))
      _ = _ := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
  by_contra! h
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 / 5) h.le 3
  exact (show ¬ (2 / 5 : ℝ) ^ 3 ≤ 1 / 16 by norm_num) (hp.trans hc)

private lemma epsilon_le (hd : 3 ≤ d) : epsilon d ≤ 1 / 128 := by
  have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ d := by
    exact (show (8 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) by norm_num).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd)
  have hs : 1 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (by positivity : 0 ≤ (d : ℝ) / 2)
  unfold epsilon
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  simp only [one_mul]
  exact (show (128 : ℝ) ≤ 16 * (2 : ℝ) ^ d by linarith only [hpow]).trans
    (le_mul_of_one_le_right (by positivity) hs)

/-- (90). No division by the initial energy, including when E = 0. -/
theorem base_terminal (p : Strip d ν E T k R) (hd : 3 ≤ d) (hv : 0 < ν)
    (he : 0 ≤ E) (ht : 0 < T) (hscale : k ^ 2 * T = scale d ν) (hb : BaseRate p) :
    p.Y 0 T ≤ 7 / 17 * E := by
  have hrate (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) T) :
      p.dY 0 r + 2 * ν * k ^ 2 * p.Y 0 r ≤ 2 * ν * k ^ 2 * (epsilon d * E) := by
    linarith only [hb r hr]
  have h := damped (y := p.Y 0) (dy := p.dY 0) (L := 2 * ν * k ^ 2)
    ht (epsilon_pos d).le he
    (p.energy 0 ⟨le_rfl, ht.le⟩) (p.con 0) (p.diff 0) hrate
  rw [sub_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ he)
  linarith only [base_exp hd hv hscale, epsilon_le hd]

/-- Weighted partial sums in (91), with a geometric remainder retained
through the induction so that only the first term uses (90). -/
theorem partial_bound (p : Strip d ν E T k R) (he : 0 ≤ E)
    (h0 : p.Y 0 T ≤ 7 / 17 * E) (hy : ∀ i, p.Y i T ≤ E * beta d ^ i) (n : ℕ) :
    (∑ i ∈ Finset.range n, weight d ^ i * p.Y i T) ≤ 14 / 17 * E := by
  have hβ : weight d * beta d = 7 / 24 := by
    unfold beta
    linarith only [ratio_exact d]
  have hterm (i : ℕ) : weight d ^ i * p.Y i T ≤ E * (7 / 24 : ℝ) ^ i := by
    refine (mul_le_mul_of_nonneg_left (hy i) (pow_nonneg (weight_pos d).le _)).trans_eq ?_
    rw [← hβ, mul_pow]
    ring
  have hsum (m : ℕ) :
      (∑ i ∈ Finset.range (m+1), weight d ^ i * p.Y i T) +
        7 / 17 * E * (7 / 24 : ℝ) ^ m ≤ 14 / 17 * E := by
    induction m with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero]
      linarith only [h0]
    | succ m ih =>
      have h := hterm (m+1)
      rw [Finset.sum_range_succ]
      rw [pow_succ (7 / 24 : ℝ) m] at h ⊢
      linarith! only [ih, h]
  cases n with
  | zero =>
    rw [Finset.sum_range_zero]
    positivity
  | succ m =>
    have hr : 0 ≤ 7 / 17 * E * (7 / 24 : ℝ) ^ m := by positivity
    exact (le_add_of_nonneg_right hr).trans (hsum m)

/-- (91), including convergence of the series. -/
theorem weighted_series (p : Strip d ν E T k R) (he : 0 ≤ E) (ht : 0 < T)
    (h0 : p.Y 0 T ≤ 7 / 17 * E) (hy : ∀ i, p.Y i T ≤ E * beta d ^ i) :
    Summable (fun i => weight d ^ i * p.Y i T) ∧
      (∑' i, weight d ^ i * p.Y i T) ≤ 14 / 17 * E := by
  have hn (i : ℕ) : 0 ≤ weight d ^ i * p.Y i T :=
    mul_nonneg (pow_nonneg (weight_pos d).le _) (p.massNonneg ht i)
  have hb := partial_bound p he h0 hy
  exact ⟨summable_of_sum_range_le hn hb, Real.tsum_le_of_sum_range_le hn hb⟩

def improved (d : ℕ) : ℝ := (3 + 14 * Dyadic.weight d) / 17

theorem improved_lt_weight (hd : 3 ≤ d) : improved d < weight d := by
  have hw : (4 : ℝ) ≤ weight d :=
    (show (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) by norm_num).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 2 ≤ d-1 by omega))
  unfold improved
  linarith only [hw]

/-- (92)–(93). The finite telescope keeps the subtracted top boundary
term until its sign is known. Then exhaustion gives the full charge. -/
theorem terminal (p : Strip d ν E T k R) (hd : 3 ≤ d) (hv : 0 < ν)
    (he : 0 ≤ E) (ht : 0 < T) (hk : 0 < k) (hscale : k ^ 2 * T = scale d ν)
    (hel : Eligible d ν E T) (hf : Fast p) (hb : BaseRate p) :
    R ≤ k ^ (d-1) * (improved d * E) := by
  have hy (i : ℕ) : p.Y i T ≤ E * beta d ^ i :=
    delayed p hd hv he ht hk hscale hel hf i T
      ⟨(scaled_closed ht (delay_range i)).2, le_rfl⟩
  have h0 := base_terminal p hd hv he ht hscale hb
  have hw : 1 ≤ weight d := by
    unfold weight
    linarith only [linear_count (d-1), show (0 : ℝ) ≤ ((d-1 : ℕ) : ℝ) by positivity]
  apply le_of_tendsto p.exhaustion
  refine Eventually.of_forall fun n => ?_
  have hmass := mul_nonneg (pow_nonneg hk.le (d-1))
    (mul_nonneg (pow_nonneg (weight_pos d).le n) (p.massNonneg ht n))
  refine ((le_add_of_nonneg_right hmass).trans (p.telescope n)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hk.le _)
  unfold improved
  linarith only [mul_le_mul_of_nonneg_left (partial_bound p he h0 hy n) (sub_nonneg.mpr hw)]

end MMSMPhysical.TotalAction.Realize.R05
end
