import Mathlib

/-! C08 and C09. Finite constructions over an ordered field.
Both accept rational inputs. The analytic interpretation of a supplied
moment sequence is separate from the finite mass identities. -/
set_option autoImplicit false

namespace URHConditional.FRONTIER10A.C08

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def hinge (n x : K) : K := max (1 / n - 1 / x) 0

def diff (D : K → K) (r q : K) : K :=
  D (r * q) + r⁻¹ * D (q / r) - (1 + r⁻¹) * D q

/-- Four mixed contributions from adjacent jumps at (1,r) and (q,rq).
At q = r the shared endpoint uses D(1) = 0 for the intended jump kernel. -/
def mixed (D : K → K) (r q w : K) : K :=
  -((-1) * (-w) * D q + (-1) * w * D (r*q) +
    (-w) * D (q/r) / r + w * D q / r)

theorem mixed_eq (D : K → K) (r q w : K) :
    mixed D r q w = w * diff D r q := by
  simp only [mixed, diff, div_eq_mul_inv]
  ring

theorem affine_zero (a b r q : K) (hr : 0 < r) (hq : 0 < q) :
    diff (fun x => a + b / x) r q = 0 := by
  unfold diff
  field_simp <;> ring

private theorem on_left {n x : K} (hn : 0 < n) (h : n ≤ x) :
    hinge n x = 1 / n - 1 / x :=
  max_eq_left (sub_nonneg.mpr (one_div_le_one_div_of_le hn h))

private theorem on_right {n x : K} (hx : 0 < x) (h : x ≤ n) :
    hinge n x = 0 :=
  max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le hx h))

theorem active_iff {n r q : K} (hn : 0 < n) (hr : 1 < r) (hq : 0 < q) :
    diff (hinge n) r q ≠ 0 ↔ q / r < n ∧ n < r * q := by
  have rp : 0 < r := lt_trans zero_lt_one hr
  have qp : 0 < q / r := div_pos hq rp
  have lo : q / r ≤ q := div_le_self hq.le hr.le
  have hi : q ≤ r * q := le_mul_of_one_le_left hq.le hr.le
  constructor
  · intro h
    constructor
    · by_contra! hle
      apply h
      unfold diff
      rw [on_left hn ((hle.trans lo).trans hi), on_left hn hle, on_left hn (hle.trans lo)]
      field_simp <;> ring
    · by_contra! hge
      apply h
      unfold diff
      rw [on_right (mul_pos rp hq) hge, on_right qp (lo.trans (hi.trans hge)),
        on_right hq (hi.trans hge)]
      ring
  · rintro ⟨hl,hu⟩
    apply ne_of_gt
    unfold diff
    rw [on_left hn hu.le, on_right qp hl.le]
    rcases le_total n q with h | h
    · rw [on_left hn h]
      have hpos := mul_pos (inv_pos.mpr rp)
        (sub_pos.mpr (one_div_lt_one_div_of_lt qp hl))
      refine lt_of_lt_of_eq hpos ?_
      field_simp <;> ring
    · rw [on_right hq h]
      simpa only [mul_zero, add_zero, sub_zero] using
        (sub_pos.mpr (one_div_lt_one_div_of_lt hn hu))

/-- Index i represents the positive lag i+1. -/
def lag (r n : K) (i : ℕ) : K := diff (hinge n) r (r^(i+1))

theorem lag_iff {n r : K} (hn : 0 < n) (hr : 1 < r) (i : ℕ) :
    lag r n i ≠ 0 ↔ r^i < n ∧ n < r^(i+2) := by
  have rp : 0 < r := lt_trans zero_lt_one hr
  have lower : r^(i+1) / r = r^i := by
    rw [pow_succ, mul_div_cancel_right₀ _ rp.ne']
  have upper : r * r^(i+1) = r^(i+2) := by
    rw [mul_comm, pow_succ r (i+1)]
  rw [lag, active_iff hn hr (pow_pos rp (i+1)), lower, upper]

/-- Any two active lags are adjacent or equal. -/
theorem main {n r : K} (hn : 0 < n) (hr : 1 < r) {i j : ℕ}
    (hi : lag r n i ≠ 0) (hj : lag r n j ≠ 0) :
    i ≤ j + 1 ∧ j ≤ i + 1 := by
  obtain ⟨li,ui⟩ := (lag_iff hn hr i).mp hi
  obtain ⟨lj,uj⟩ := (lag_iff hn hr j).mp hj
  constructor
  · by_contra! h
    exact (not_le_of_gt (li.trans uj)) (pow_le_pow_right₀ hr.le (show j+2 ≤ i by omega))
  · by_contra! h
    exact (not_le_of_gt (lj.trans ui)) (pow_le_pow_right₀ hr.le (show i+2 ≤ j by omega))

theorem exact_node {r : K} (hr : 1 < r) (i k : ℕ) :
    lag r (r^(k+1)) i ≠ 0 ↔ i = k := by
  have rp : 0 < r := lt_trans zero_lt_one hr
  rw [lag_iff (pow_pos rp (k+1)) hr i]
  constructor
  · rintro ⟨a,b⟩
    have h₁ : i < k+1 := by
      by_contra! h
      exact (not_le_of_gt a) (pow_le_pow_right₀ hr.le h)
    have h₂ : k+1 < i+2 := by
      by_contra! h
      exact (not_le_of_gt b) (pow_le_pow_right₀ hr.le h)
    omega
  · rintro rfl
    exact ⟨pow_lt_pow_right₀ hr (by omega), pow_lt_pow_right₀ hr (by omega)⟩

end URHConditional.FRONTIER10A.C08

namespace URHConditional.FRONTIER10A.C09

open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Values of L(y^k), y = (1+x)/2, computed from the full Chebyshev table.
On the circle y^k = (1+z)^(2k) / (4^k z^k). -/
def powerMoment (h : ℕ → K) (k : ℕ) : K :=
  (∑ j ∈ range (2*k+1), ((2*k).choose j : K) * h (j-k + (k-j))) / 4^k

/-- L(y^k (1-y)^d) by finite differences. -/
def difference (μ : ℕ → K) : ℕ → ℕ → K
  | 0, k => μ k
  | d+1, k => difference μ d k - difference μ d (k+1)

/-- The factorial quotient is binomial(n,k) on k ≤ n. -/
def weight (h : ℕ → K) (n k : ℕ) : K :=
  ((n.factorial : K) / ((k.factorial : K) * ((n-k).factorial : K))) *
    difference (powerMoment h) (n-k) k

def share (n k : ℕ) : K := (k : K) / ((n : K) + 1)

theorem step (h : ℕ → K) (n k : ℕ) (hk : k ≤ n) :
    weight h n k =
      (1 - share (K := K) n k) * weight h (n+1) k + share (K := K) n (k+1) * weight h (n+1) (k+1) := by
  have hn : (0 : K) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hp : (0 : K) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hd : (0 : K) < (n-k).factorial := by exact_mod_cast Nat.factorial_pos (n-k)
  have hn1 : (0 : K) < (n : K) + 1 := by positivity
  have hk1 : (0 : K) < (k : K) + 1 := by positivity
  have he : (0 : K) < (n : K) - (k : K) + 1 := by
    have kle : (k : K) ≤ n := by exact_mod_cast hk
    linarith
  unfold weight share
  rw [show n+1-(k+1) = n-k by omega, show n+1-k = n-k+1 by omega]
  simp only [difference, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub hk]
  field_simp <;> ring

private theorem split_sum (n : ℕ) (f : ℕ → K) :
    (∑ k ∈ range (n+1), ((1 - share (K := K) n k) * f k + share (K := K) n (k+1) * f (k+1))) =
      ∑ k ∈ range (n+2), f k := by
  let L : ℕ → K := fun k => (1 - share (K := K) n k) * f k
  let R : ℕ → K := fun k => share (K := K) n k * f k
  have hp : (n : K) + 1 ≠ 0 := by positivity
  have hlast : L (n+1) = 0 := by simp [L, share, hp]
  have hfirst : R 0 = 0 := by simp [R, share]
  have a : (∑ k ∈ range (n+2), L k) = ∑ k ∈ range (n+1), L k := by
    rw [sum_range_succ, hlast, add_zero]
  have b : (∑ k ∈ range (n+2), R k) = ∑ k ∈ range (n+1), R (k+1) := by
    rw [sum_range_succ']
    simp only [hfirst, add_zero, zero_add]
  rw [sum_add_distrib]
  change (∑ k ∈ range (n+1), L k) + (∑ k ∈ range (n+1), R (k+1)) = _
  rw [← a, ← b, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro k _
  dsimp only [L,R]
  ring

theorem mass (h : ℕ → K) (n : ℕ) :
    (∑ k ∈ range (n+1), weight h n k) = h 0 := by
  induction n with
  | zero => simp [weight, difference, powerMoment]
  | succ n ih =>
    refine Eq.trans (split_sum n (weight h (n+1))).symm (Eq.trans ?_ ih)
    refine sum_congr rfl ?_
    intro k hk
    exact (step h n k (Nat.le_of_lt_succ (mem_range.mp hk))).symm

def deficit (h : ℕ → K) (n : ℕ) : K :=
  ∑ k ∈ range (n+1), max (-weight h n k) 0

private theorem deficit_nonneg (h : ℕ → K) (n : ℕ) : 0 ≤ deficit h n := by
  unfold deficit
  exact sum_nonneg fun _ _ => le_max_right _ _

theorem variation (h : ℕ → K) (n : ℕ) :
    (∑ k ∈ range (n+1), |weight h n k|) = h 0 + 2 * deficit h n := by
  unfold deficit
  rw [← mass h n, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro k _
  rcases le_total 0 (weight h n k) with hn | hn
  · rw [abs_of_nonneg hn, max_eq_right (neg_nonpos.mpr hn)]
    ring
  · rw [abs_of_nonpos hn, max_eq_left (neg_nonneg.mpr hn)]
    ring

theorem increasing (h : ℕ → K) : Monotone (deficit h) := by
  apply monotone_nat_of_le_succ
  intro n
  have hv : (∑ k ∈ range (n+1), |weight h n k|) ≤
      ∑ k ∈ range (n+2), |weight h (n+1) k| := by
    rw [← split_sum n (fun k => |weight h (n+1) k|)]
    refine sum_le_sum ?_
    intro k hk
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have hp : (0 : K) < (n : K) + 1 := by positivity
    have left : 0 ≤ 1 - share (K := K) n k := by
      apply sub_nonneg.mpr
      unfold share
      apply (div_le_iff₀ hp).mpr
      have hle : (k : K) ≤ n := by exact_mod_cast hkn
      linarith
    have right : 0 ≤ share (K := K) n (k+1) := by unfold share; positivity
    rw [step h n k hkn]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg left, abs_of_nonneg right]
  rw [variation h n, variation h (n+1)] at hv
  linarith

theorem zero_iff (h : ℕ → K) (n : ℕ) :
    deficit h n = 0 ↔ ∀ k ≤ n, 0 ≤ weight h n k := by
  constructor
  · intro hd k hk
    have he : max (-weight h n k) 0 ≤ deficit h n := by
      unfold deficit
      exact single_le_sum (f := fun j => max (-weight h n j) 0)
        (fun _ _ => le_max_right _ _) (mem_range.mpr (Nat.lt_succ_of_le hk))
    exact neg_nonpos.mp ((le_max_left _ _).trans (he.trans hd.le))
  · intro hp
    unfold deficit
    apply sum_eq_zero
    intro k hk
    exact max_eq_right (neg_nonpos.mpr (hp k (Nat.le_of_lt_succ (mem_range.mp hk))))

theorem main (h : ℕ → K) :
    (∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ deficit h n = 0) ↔
      ∀ n k : ℕ, k ≤ n → 0 ≤ weight h n k := by
  constructor
  · intro late n
    obtain ⟨m,hm,hd⟩ := late n
    have hz := deficit_nonneg h n
    exact (zero_iff h n).mp (le_antisymm ((increasing h hm).trans hd.le) hz)
  · intro hp M
    exact ⟨M, le_rfl, (zero_iff h M).mpr (hp M)⟩

/-- A certified approximation may be used for the cofinal sign test.
The levelwise error bound must be supplied by the analytic computation. -/
theorem approximate (h out : ℕ → ℝ)
    (herr : ∀ n : ℕ, |out n - deficit h n| ≤ 1 / ((n : ℝ) + 1)^2) :
    (∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ out n ≤ 1 / ((n : ℝ) + 1)) ↔
      ∀ n k : ℕ, k ≤ n → 0 ≤ weight h n k := by
  have eh (n : ℕ) : |out n - deficit h n| ≤ 1 / ((n : ℝ) + 1) := by
    refine (herr n).trans (one_div_le_one_div_of_le (by positivity) ?_)
    have hn : (0 : ℝ) ≤ n := by positivity
    nlinarith [sq_nonneg (n : ℝ)]
  constructor
  · intro late n
    apply (zero_iff h n).mp
    have hz := deficit_nonneg h n
    by_contra he
    have hp : 0 < deficit h n := lt_of_le_of_ne hz (Ne.symm he)
    obtain ⟨m,hm⟩ := exists_nat_gt (2 / deficit h n)
    obtain ⟨j,hj,haccept⟩ := late (max m n)
    have hmn : (m : ℝ) ≤ j := by exact_mod_cast (max_le_iff.mp hj).1
    have hlarge : 2 / deficit h n < (j : ℝ) + 1 := by linarith
    have hsmall : 2 / ((j : ℝ) + 1) < deficit h n := by
      rw [div_lt_iff₀ (by positivity : 0 < (j : ℝ) + 1), mul_comm]
      exact (div_lt_iff₀ hp).mp hlarge
    have hmon := increasing h (max_le_iff.mp hj).2
    have eb := (abs_le.mp (eh j)).1
    rw [div_eq_mul_inv] at hsmall haccept eb
    linarith only [hsmall, haccept, eb, hmon]
  · intro hp M
    refine ⟨M, le_rfl, ?_⟩
    have hb := (abs_le.mp (eh M)).2
    rw [(zero_iff h M).mpr (hp M), sub_zero] at hb
    exact hb

end URHConditional.FRONTIER10A.C09
