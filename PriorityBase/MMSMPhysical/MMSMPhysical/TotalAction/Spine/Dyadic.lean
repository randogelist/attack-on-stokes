import MMSMPhysical.TotalAction.Spine.Prelude

/-!
BX29, equations (56)–(58). All times in a Terminal are normalized
to [0,1] *after* fixing a physical observation time t. The estimates
on different dyadic time blocks may use different spectral cutoffs.
The residual PDE and Fourier inputs are fields of Terminal and TailData.
-/

noncomputable section

open Filter Topology
open scoped ENNReal

namespace MMSMPhysical.TotalAction.Dyadic

set_option autoImplicit false
set_option maxHeartbeats 1600000

def weight (d : ℕ) : ℝ := (2 : ℝ) ^ (d - 1)

def ratio (d : ℕ) : ℝ := (1 / 2 : ℝ) / weight d

def budget (d : ℕ) (E : ℝ) (j : ℕ) : ℝ := E * ratio d ^ j

def delay (j : ℕ) : ℝ := 1 - (1 / 4 : ℝ) ^ j

def peak (d : ℕ) (E : ℝ) : ℝ := (1 + 2 * weight d) * E

lemma weight_pos (d : ℕ) : 0 < weight d := by
  unfold weight
  positivity

lemma ratio_pos (d : ℕ) : 0 < ratio d :=
  div_pos (by norm_num) (weight_pos d)

lemma budget_nonneg (d : ℕ) {E : ℝ} (hE : 0 ≤ E) (j : ℕ) :
    0 ≤ budget d E j :=
  mul_nonneg hE (pow_nonneg (ratio_pos d).le _)

lemma ratio_exact (d : ℕ) : weight d * ratio d = 1 / 2 := by
  unfold ratio
  have hw := (weight_pos d).ne'
  field_simp <;> ring

lemma ratio_dyadic (d : ℕ) (hd : 1 ≤ d) : ratio d = ((2 : ℝ) ^ d)⁻¹ := by
  have he : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have hpow : (2 : ℝ) ^ (d - 1) * 2 = 2 ^ d := by rw [← pow_succ, he]
  unfold ratio weight
  rw [← hpow]
  field_simp <;> ring

lemma half_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) ≤ 2 := by
  have eqn : (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) +
      2 * (1 / 2 : ℝ) ^ n = 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  linarith [show 0 ≤ (1 / 2 : ℝ) ^ n by positivity]

lemma decay {d : ℕ} {a : ℝ}
    (ha : ((↑(d - 1 + 2 : ℕ) : ℝ) * Real.log 2) ≤ a) :
    Real.exp (-a) ≤ ratio d / 2 := by
  calc
    Real.exp (-a) ≤ Real.exp (-((↑(d - 1 + 2 : ℕ) : ℝ) * Real.log 2)) :=
      Real.exp_le_exp.mpr (neg_le_neg ha)
    _ = ratio d / 2 := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      unfold ratio weight
      rw [pow_add]
      field_simp <;> ring

/-- Divide elapsed time by the exact waiting increment. At the physical
cutoff k²=ℓ/(3νt), this is 2ν(2^(j+1) k)² t (s - delay j). -/
def cooling (d j : ℕ) (s : ℝ) : ℝ :=
  ((↑(d - 1 + 2 : ℕ) : ℝ) * Real.log 2) *
    ((s - delay j) / (delay (j + 1) - delay j))

lemma delay_increment (j : ℕ) :
    delay (j + 1) - delay j = (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ j := by
  unfold delay
  rw [pow_succ]
  ring

lemma wait_bound (d j : ℕ) (s : ℝ) (hs : delay (j + 1) ≤ s) :
    Real.exp (-(cooling d j s)) ≤ ratio d / 2 := by
  have hd : 0 < delay (j + 1) - delay j := by
    rw [delay_increment]
    positivity
  have hq : 1 ≤ (s - delay j) / (delay (j + 1) - delay j) := by
    rw [le_div_iff₀ hd, one_mul]
    exact sub_le_sub_right hs _
  apply decay
  unfold cooling
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact le_mul_of_one_le_right (by positivity) hq

/-- At time t, take k² = ℓ/(3νt). The j-th high energy is the L²
mass above 2^j k. The forcing term uses 3Mε ≤ 2^(-d-1).
Only integrated inequalities on the active classical strip are needed.
The partial charges truncate the spectral integral at 2^n k. -/
structure Terminal (d : ℕ) (E k R : ℝ) where
  hk : 0 ≤ k
  hR : 0 ≤ R
  high : ℕ → ℝ → ℝ
  partialCharge : ℕ → ℝ
  base : ∀ s ∈ Set.Icc (0 : ℝ) 1, high 0 s ≤ E
  integrated : ∀ j s, delay (j + 1) ≤ s → s ≤ 1 →
    (∀ i ≤ j, ∀ r ∈ Set.Icc (delay i) s, high i r ≤ budget d E i) →
    high (j + 1) s ≤ (Real.exp (-(cooling d j s)) + ratio d / 2) * budget d E j
  annuli : ∀ n, partialCharge n ≤ k ^ (d - 1) *
    (E + ∑ j ∈ Finset.range n, weight d ^ (j + 1) * high j 1)
  limit : Tendsto partialCharge atTop (𝓝 R)

variable {d N : ℕ} {E k R K B : ℝ}

/-- Equation (56), including every preceding time interval required
by the transport estimate. -/
theorem high_bound (hE : 0 ≤ E) (u : Terminal d E k R) (n : ℕ) :
    ∀ s ∈ Set.Icc (delay n) 1, u.high n s ≤ budget d E n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simpa [delay, budget] using u.base
    | succ j =>
      intro s hs
      have hist : ∀ i ≤ j, ∀ r ∈ Set.Icc (delay i) s, u.high i r ≤ budget d E i := by
        intro i hi r hr
        exact ih i (Nat.lt_succ_of_le hi) r ⟨hr.1, hr.2.trans hs.2⟩
      refine (u.integrated j s hs.1 hs.2 hist).trans ?_
      calc
        _ ≤ (ratio d / 2 + ratio d / 2) * budget d E j :=
          mul_le_mul_of_nonneg_right
            (add_le_add (wait_bound d j s hs.1) le_rfl)
            (budget_nonneg d hE j)
        _ = budget d E (j + 1) := by
          unfold budget
          rw [pow_succ]
          ring

lemma annulus_cost (d j : ℕ) (E : ℝ) :
    weight d ^ (j + 1) * budget d E j =
      weight d * E * (1 / 2 : ℝ) ^ j := by
  unfold budget
  rw [← ratio_exact d, mul_pow, pow_succ]
  ring

/-- Equation (57) at 2s=d−1. The energy decay and the Sobolev weight
leave a factor of exactly 1/2 per shell. -/
theorem critical_charge (hE : 0 ≤ E) (u : Terminal d E k R) :
    R ≤ k ^ (d - 1) * peak d E := by
  apply le_of_tendsto u.limit
  refine Eventually.of_forall fun n => (u.annuli n).trans ?_
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg u.hk _)
  have shell : (∑ j ∈ Finset.range n, weight d ^ (j + 1) * u.high j 1) ≤
      ∑ j ∈ Finset.range n, weight d * E * (1 / 2 : ℝ) ^ j := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← annulus_cost d j E]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (weight_pos d).le _)
    have hdelay : delay j ≤ 1 := sub_le_self _ (by positivity)
    exact high_bound hE u j 1 ⟨hdelay, le_rfl⟩
  rw [← Finset.mul_sum] at shell
  have h := shell.trans
    (mul_le_mul_of_nonneg_left (half_sum n) (mul_nonneg (weight_pos d).le hE))
  unfold peak
  linarith

/-- Input on dyadic blocks of *native indices*. Index m represents
physical time m+1. Pick t attaining the maximum of the squared critical
Sobolev norm R on [N·2^j+1,N·2^(j+1)+1], so B=N/ν³ and K=ℓ/(3νN)
suffice. N is large enough for every chosen observation to be admissible.
Only the first finite window and finite block comparisons occur here. -/
structure TailData (d N : ℕ) (E K B : ℝ) (J : ℕ → ℝ≥0∞) : Prop where
  dim : 3 ≤ d
  start : 1 ≤ N
  hE : 0 ≤ E
  hK : 0 ≤ K
  hB : 0 ≤ B
  mono : Monotone J
  first : J N < ⊤
  blocks : ∀ j : ℕ, ∃ k R : ℝ, Nonempty (Terminal d E k R) ∧
    k ^ 2 ≤ K * (1 / 2 : ℝ) ^ j ∧
    J (N * 2 ^ (j + 1)) ≤ J (N * 2 ^ j) +
      ENNReal.ofReal (B * (2 : ℝ) ^ j * R ^ 2)

def blockCost (d : ℕ) (E K B : ℝ) : ℝ := B * K ^ (d - 1) * peak d E ^ 2

lemma block_cost (hd : 3 ≤ d) (hE : 0 ≤ E) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (u : Terminal d E k R) (j : ℕ) (hk : k ^ 2 ≤ K * (1 / 2 : ℝ) ^ j) :
    B * (2 : ℝ) ^ j * R ^ 2 ≤ blockCost d E K B * (1 / 2 : ℝ) ^ j := by
  have hp := pow_le_pow_left₀ (sq_nonneg k) hk (d - 1)
  rw [mul_pow] at hp
  have hsmall : (1 / 2 : ℝ) ^ j ≤ 1 := by
    clear hk hp
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      linarith
  have hh : ((1 / 2 : ℝ) ^ j) ^ (d - 1) ≤ ((1 / 2 : ℝ) ^ j) ^ 2 :=
    pow_le_pow_of_le_one (by positivity) hsmall (by omega)
  have hpow : (k ^ (d - 1)) ^ 2 ≤ K ^ (d - 1) * ((1 / 2 : ℝ) ^ j) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact hp.trans (mul_le_mul_of_nonneg_left hh (pow_nonneg hK _))
  have hs := pow_le_pow_left₀ u.hR (critical_charge hE u) 2
  rw [mul_pow] at hs
  have cancel : (2 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j) ^ 2 = (1 / 2 : ℝ) ^ j := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
    norm_num
  calc
    _ ≤ B * (2 : ℝ) ^ j * (K ^ (d - 1) * ((1 / 2 : ℝ) ^ j) ^ 2 * peak d E ^ 2) :=
      mul_le_mul_of_nonneg_left
        (hs.trans (mul_le_mul_of_nonneg_right hpow (sq_nonneg _))) (by positivity)
    _ = blockCost d E K B * ((2 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j) ^ 2) := by
      unfold blockCost
      ring
    _ = _ := by rw [cancel]

variable {J : ℕ → ℝ≥0∞}

/-- Dyadic, non-sharp version of the time summation in (58).
The full action is bounded without subtracting any infinite quantities. -/
theorem total_le (h : TailData d N E K B J) :
    (⨆ n, J n) ≤ J N + ENNReal.ofReal (blockCost d E K B * 2) := by
  let D := blockCost d E K B
  have hD : 0 ≤ D :=
    mul_nonneg (mul_nonneg h.hB (pow_nonneg h.hK _)) (sq_nonneg _)
  have step (j : ℕ) :
      J (N * 2 ^ (j + 1)) ≤ J (N * 2 ^ j) +
      ENNReal.ofReal (D * (1 / 2 : ℝ) ^ j) := by
    obtain ⟨k, R, ⟨u⟩, hk, hJ⟩ := h.blocks j
    exact hJ.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (block_cost h.dim h.hE h.hK h.hB u j hk)))
  have partialBound (j : ℕ) :
      J (N * 2 ^ j) ≤ J N +
        ENNReal.ofReal (D * ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      refine (step j).trans ?_
      calc
        _ ≤ (J N + ENNReal.ofReal (D * ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ i)) +
            ENNReal.ofReal (D * (1 / 2 : ℝ) ^ j) := add_le_add ih le_rfl
        _ = _ := by
          rw [add_assoc, Finset.sum_range_succ, mul_add,
            ENNReal.ofReal_add (by positivity) (by positivity)]
  refine iSup_le fun n => ?_
  have hcofinal : n + 1 ≤ N * 2 ^ n := by
    induction n with
    | zero => simpa using h.start
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      omega
  exact (h.mono (Nat.le_of_succ_le hcofinal)).trans
    ((partialBound n).trans (add_le_add le_rfl
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (half_sum n) hD))))

theorem total_lt_top (h : TailData d N E K B J) : (⨆ n, J n) < ⊤ :=
  (total_le h).trans_lt (ENNReal.add_lt_top.mpr ⟨h.first, ENNReal.ofReal_lt_top⟩)

end MMSMPhysical.TotalAction.Dyadic

end
