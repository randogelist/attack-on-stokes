import Mathlib.Data.Nat.Find
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Anchor

/-!
BX06. A continued-fraction band gives an active cap. Two successive low
active caps force a score at least 3/4 at the following ordinary cap.
Only the recurrence, tail and best-approximation identities enter.
-/
namespace KThetaAnchor.Active

open KThetaAnchor.Anchor
noncomputable section

/-- AX03 expressed without floors. Index n refers to the band from q n
to q (n+1), with upper endpoint excluded. -/
structure Data (x : ℝ) where
  q : ℕ → ℤ
  a : ℕ → ℤ
  t : ℕ → ℝ
  initial : q 0 = 1
  pos : ∀ n, 0 < q n
  digit : ∀ n, 1 ≤ a n
  recurrence : ∀ n, q (n+2) = a n * q (n+1) + q n
  tail_pos : ∀ n, 0 < t n
  tail_lt : ∀ n, t n < 1
  tail : ∀ n, ((a n : ℝ) + t (n+1)) * t n = 1
  band : ∀ n j, q n ≤ cap j → cap j < q (n+1) →
    score (cap j) x * ((q (n+1) : ℝ) + t n * q n) = (cap j : ℝ)

variable {x : ℝ}

theorem cap_step (j : ℕ) : cap (j+1) = 4 * cap j := by
  unfold cap
  rw [pow_succ]
  ring

private theorem cap_growth (j : ℕ) : (j : ℤ) < cap j := by
  induction j with
  | zero => exact cap_ge_one 0
  | succ j ih =>
    rw [cap_step, Nat.cast_succ]
    omega

private theorem cap_factor {j k : ℕ} (h : j ≤ k) :
    ∃ A : ℤ, 1 ≤ A ∧ cap k = A * cap j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  have hp : (0 : ℤ) < 4^i := by positivity
  refine ⟨4^i, by omega, ?_⟩
  unfold cap
  rw [pow_add]
  ring

private theorem cap_le {j k : ℕ} (h : j ≤ k) : cap j ≤ cap k := by
  obtain ⟨A, hA, hmul⟩ := cap_factor h
  have hp : 0 ≤ cap j := by linarith [cap_ge_one j]
  linarith only [hmul, mul_le_mul_of_nonneg_right hA hp]

private theorem first_cross (f : ℕ → ℤ) (B : ℤ) (J : ℕ) (h : f J ≤ B)
    (hu : ∃ k, J ≤ k ∧ B < f k) :
    ∃ n, J ≤ n ∧ f n ≤ B ∧ B < f (n+1) := by
  classical
  have hmin := Nat.find_spec hu
  have hlt : J < Nat.find hu := by
    refine lt_of_le_of_ne hmin.1 ?_
    intro hEq
    exact (not_lt_of_ge h) (hEq.symm ▸ hmin.2)
  let n := Nat.find hu - 1
  have hn : n + 1 = Nat.find hu := by dsimp [n]; omega
  have hJ : J ≤ n := by omega
  refine ⟨n, hJ, ?_, by rw [hn]; exact hmin.2⟩
  by_contra hbad
  have hle := Nat.find_min' hu (show J ≤ n ∧ B < f n from ⟨hJ, lt_of_not_ge hbad⟩)
  omega

private theorem next_cap {J : ℕ} {q : ℤ} (h : cap J < q) :
    ∃ j, J ≤ j ∧ cap j < q ∧ q ≤ 4 * cap j := by
  have hhi : q - 1 < cap (J+q.toNat) := by
    have := cap_growth (J+q.toNat)
    rw [Nat.cast_add] at this
    omega
  obtain ⟨j,hj,hlo,hhi'⟩ := first_cross cap (q-1) J (by omega)
    ⟨J+q.toNat, by omega, hhi⟩
  rw [cap_step] at hhi'
  exact ⟨j, hj, by omega, by omega⟩

private theorem Data.growth (D : Data x) (n : ℕ) : (n : ℤ) < D.q (n+1) := by
  induction n with
  | zero => exact D.pos 1
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right (D.digit n) (D.pos (n+1)).le
    rw [one_mul] at h
    change ((n+1 : ℕ) : ℤ) < D.q (n+2)
    rw [Nat.cast_succ, D.recurrence n]
    have := D.pos n
    omega

private theorem Data.low (D : Data x) {n j : ℕ}
    (hp : D.q n ≤ cap j) (hq : cap j < D.q (n+1))
    (hs : score (cap j) x ≤ 1/4) :
    (4 : ℝ) * cap j ≤ D.q (n+1) + D.t n * D.q n ∧
    4 * cap j < D.q (n+2) := by
  have hpos : (0 : ℝ) < D.q n := by exact_mod_cast D.pos n
  have hpos' : (0 : ℝ) < D.q (n+1) := by exact_mod_cast D.pos (n+1)
  have ht := D.tail_pos n
  have hden : 0 < (D.q (n+1) : ℝ) + D.t n * D.q n := by positivity
  have hl : (4 : ℝ) * cap j ≤ D.q (n+1) + D.t n * D.q n := by
    linarith only [D.band n j hp hq, mul_le_mul_of_nonneg_right hs hden.le]
  have hgap : (4 : ℝ) * cap j < (D.q (n+1) : ℝ) + D.q n := by
    linarith only [hl, mul_lt_mul_of_pos_right (D.tail_lt n) hpos]
  have hgap' : 4 * cap j < D.q (n+1) + D.q n := by exact_mod_cast hgap
  refine ⟨hl, ?_⟩
  linarith only [hgap', D.recurrence n,
    mul_le_mul_of_nonneg_right (D.digit n) (D.pos (n+1)).le]

/-- The determinant identity at two consecutive ordinary caps when the
first cap is low and active. -/
private theorem Data.adjacent (D : Data x) {n j : ℕ}
    (hp : D.q n ≤ cap j) (hq : cap j < D.q (n+1)) (h4 : D.q (n+1) ≤ 4 * cap j)
    (hs : score (cap j) x ≤ 1/4) :
    4 * (D.q (n+1) : ℝ) * score (cap j) x + D.q n * score (cap (j+1)) x =
      4 * (cap j : ℝ) := by
  have hn := (D.low hp hq hs).2
  have hz := D.band (n+1) (j+1) (by rw [cap_step]; exact h4)
    (by rw [cap_step]; exact hn)
  have hc : (cap (j+1) : ℝ) = 4 * (cap j : ℝ) := by exact_mod_cast cap_step j
  rw [hc] at hz
  change score (cap (j+1)) x * ((D.q (n+2) : ℝ) + D.t (n+1) * D.q (n+1)) =
      4 * (cap j : ℝ) at hz
  have hrec : (D.q (n+2) : ℝ) = (D.a n : ℝ) * D.q (n+1) + D.q n := by
    exact_mod_cast D.recurrence n
  have heq : (D.q (n+1) : ℝ) + D.t n * D.q n =
      D.t n * ((D.q (n+2) : ℝ) + D.t (n+1) * D.q (n+1)) := by
    rw [hrec]
    linear_combination (-(D.q (n+1) : ℝ)) * D.tail n
  have hz' : score (cap (j+1)) x * ((D.q (n+1) : ℝ) + D.t n * D.q n) =
      D.t n * (4 * (cap j : ℝ)) := by
    rw [heq, ← mul_assoc, mul_comm (score _ _) (D.t n), mul_assoc, hz]
  have hpos : (0 : ℝ) < D.q n := by exact_mod_cast D.pos n
  have hpos' : (0 : ℝ) < D.q (n+1) := by exact_mod_cast D.pos (n+1)
  have ht := D.tail_pos n
  have hden : 0 < (D.q (n+1) : ℝ) + D.t n * D.q n := by positivity
  apply mul_right_cancel₀ hden.ne'
  linear_combination 4 * (D.q (n+1) : ℝ) * D.band n j hp hq + (D.q n : ℝ) * hz'

/-- Formula (11). The adjacent bands at j and k have only one new
convergent denominator each. Their low scores force a high next score. -/
theorem BX06_three_quarters (D : Data x) {n j k : ℕ} (hjk : j ≤ k)
    (hp : D.q n ≤ cap j) (hq : cap j < D.q (n+1))
    (h4 : D.q (n+1) ≤ 4 * cap j)
    (hq' : D.q (n+1) ≤ cap k) (hr : cap k < D.q (n+2))
    (hr4 : D.q (n+2) ≤ 4 * cap k)
    (hj : score (cap j) x ≤ 1/4) (hk : score (cap k) x ≤ 1/4) :
    3/4 ≤ score (cap (k+1)) x := by
  obtain ⟨A,hA,hC⟩ := cap_factor hjk
  have hsmall := (D.low hp hq hj).1
  have hlt : D.a n < A := by
    by_contra hbad
    have h₁ : (A : ℝ) ≤ D.a n := by exact_mod_cast (le_of_not_gt hbad)
    have h₂ : (0 : ℝ) < D.q n := by exact_mod_cast D.pos n
    have h₃ : (0 : ℝ) ≤ D.a n := by exact_mod_cast (show 0 ≤ D.a n by omega)
    have htail : (D.a n : ℝ) * D.t n < 1 := by
      nlinarith only [D.tail n, mul_pos (D.tail_pos (n+1)) (D.tail_pos n)]
    have hB : 0 < (cap j : ℝ) := by
      exact_mod_cast (show 0 < cap j by linarith [cap_ge_one j])
    have hC' : (cap k : ℝ) = (A : ℝ) * cap j := by exact_mod_cast hC
    have hR : (D.a n : ℝ) * D.q (n+1) + D.q n ≤ 4 * (cap k : ℝ) := by
      rw [D.recurrence n] at hr4
      exact_mod_cast hr4
    rw [hC'] at hR
    nlinarith only [hR, mul_le_mul_of_nonneg_left hsmall h₃,
      mul_lt_mul_of_pos_right htail h₂, mul_le_mul_of_nonneg_right h₁ hB.le]
  have hgap : D.q (n+2) ≤ 4 * cap k - 3 * cap j := by
    have ha : D.a n ≤ A-1 := by omega
    nlinarith only [D.recurrence n, hp, hC,
      mul_le_mul_of_nonneg_right ha (D.pos (n+1)).le,
      mul_le_mul_of_nonneg_left h4 (show 0 ≤ A-1 by omega)]
  have he := D.adjacent (n := n+1) hq' hr hr4 hk
  have hgap' : (D.q (n+2) : ℝ) ≤ 4 * (cap k : ℝ) - 3 * cap j := by exact_mod_cast hgap
  have h4' : (D.q (n+1) : ℝ) ≤ 4 * (cap j : ℝ) := by exact_mod_cast h4
  have hpos : (0 : ℝ) < D.q (n+1) := by exact_mod_cast D.pos (n+1)
  have hpos' : (0 : ℝ) < D.q (n+2) := by exact_mod_cast D.pos (n+2)
  change 4 * (D.q (n+2) : ℝ) * score (cap k) x + D.q (n+1) * score (cap (k+1)) x =
      4 * (cap k : ℝ) at he
  by_contra hbad
  have hbad' := mul_lt_mul_of_pos_left (lt_of_not_ge hbad) hpos
  nlinarith only [he, hgap', h4', hbad', mul_le_mul_of_nonneg_left hk hpos'.le]

/-- Formula (12) in cofinal form. The strict 1/4 threshold differs
from the uniform excess over 1/3 required by H3. -/
theorem BX06_cofinal (D : Data x) :
    ∀ J : ℕ, ∃ i ≥ J, (1 : ℝ)/4 < score (cap i) x := by
  intro J
  have h0 : D.q 0 ≤ cap J := by rw [D.initial]; exact cap_ge_one J
  have hhi : cap J < D.q ((cap J).toNat+1) := by
    have := D.growth (cap J).toNat
    omega
  obtain ⟨n,_,hprev,hentry⟩ := first_cross D.q (cap J) 0 h0
    ⟨(cap J).toNat+1, Nat.zero_le _, hhi⟩
  obtain ⟨j,hJ,hq,h4⟩ := next_cap hentry
  have hp := hprev.trans (cap_le hJ)
  by_cases hj : 1/4 < score (cap j) x
  · exact ⟨j,hJ,hj⟩
  have hlow := (D.low hp hq (le_of_not_gt hj)).2
  have hstart : cap (j+1) < D.q (n+2) := by rw [cap_step]; exact hlow
  obtain ⟨k,hk,hr,hr4⟩ := next_cap hstart
  have hq' : D.q (n+1) ≤ cap k := by
    have h := cap_le hk
    rw [cap_step] at h
    exact h4.trans h
  by_cases h : 1/4 < score (cap k) x
  · exact ⟨k,by omega,h⟩
  have hbig := BX06_three_quarters D (by omega : j ≤ k) hp hq h4 hq' hr hr4
    (le_of_not_gt hj) (le_of_not_gt h)
  exact ⟨k+1,by omega,by linarith only [hbig]⟩

end
end KThetaAnchor.Active
