import Mathlib

set_option autoImplicit false
noncomputable section
namespace FRONTIER10B.C08

def hinge (j x : ℝ) : ℝ := max (1 / j - 1 / x) 0

def lag (r j x : ℝ) : ℝ :=
  hinge j (r*x) + (1/r) * hinge j (x/r) - (1+1/r) * hinge j x

def left (r j q : ℝ) : ℝ := 1/j - 1/(r*q)
def right (r j q : ℝ) : ℝ := 1/(r*q) - 1/(r*j)

theorem hinge_zero {j x : ℝ} (hx : 0 < x) (h : x ≤ j) :
    hinge j x = 0 := by
  exact max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le hx h))

theorem hinge_open {j x : ℝ} (hj : 0 < j) (h : j ≤ x) :
    hinge j x = 1/j - 1/x := by
  exact max_eq_left (sub_nonneg.mpr (one_div_le_one_div_of_le hj h))

theorem lag_before {r j x : ℝ} (hr : 1 < r) (hx : 0 < x)
    (h : r*x ≤ j) : lag r j x = 0 := by
  have hr0 : 0 < r := by linarith
  have hxj : x ≤ j := (le_mul_of_one_le_left hx.le hr.le).trans h
  have hdiv : x/r ≤ x := (div_le_iff₀ hr0).mpr (le_mul_of_one_le_right hx.le hr.le)
  rw [lag, hinge_zero (by positivity) h, hinge_zero (div_pos hx hr0) (hdiv.trans hxj),
    hinge_zero hx hxj]
  ring

theorem lag_after {r j x : ℝ} (hr : 1 < r) (hj : 0 < j)
    (h : j ≤ x/r) : lag r j x = 0 := by
  have hr0 : 0 < r := by linarith
  have hm := (le_div_iff₀ hr0).mp h
  have hjx : j ≤ x := (le_mul_of_one_le_right hj.le hr.le).trans hm
  have hx : 0 < x := hj.trans_le hjx
  have hjr : j ≤ r*x := hjx.trans (le_mul_of_one_le_left hx.le hr.le)
  rw [lag, hinge_open hj hjr, hinge_open hj h, hinge_open hj hjx]
  field_simp
  <;> ring

theorem two_lags {r j q : ℝ} (hr : 1 < r) (hq : 0 < q)
    (hlo : q ≤ j) (hhi : j < r*q) :
    lag r j q = left r j q ∧ lag r j (r*q) = right r j q ∧
      0 < left r j q ∧ left r j q + right r j q = (1-1/r)/j := by
  have hr0 : 0 < r := by linarith
  have hj := hq.trans_le hlo
  have hdiv : q/r ≤ q := (div_le_iff₀ hr0).mpr (le_mul_of_one_le_right hq.le hr.le)
  have he : r*q/r = q := by rw [mul_comm, mul_div_cancel_right₀ _ hr0.ne']
  have hrr : j ≤ r*(r*q) :=
    hhi.le.trans (le_mul_of_one_le_left (mul_pos hr0 hq).le hr.le)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lag, hinge_open hj hhi.le, hinge_zero (div_pos hq hr0) (hdiv.trans hlo),
      hinge_zero hq hlo]
    unfold left
    ring
  · rw [lag, he, hinge_open hj hrr, hinge_zero hq hlo, hinge_open hj hhi.le]
    unfold right
    field_simp
    <;> ring
  · exact sub_pos.mpr (one_div_lt_one_div_of_lt hj hhi)
  · unfold left right
    field_simp
    <;> ring

theorem aligned {r q : ℝ} : right r q q = 0 := sub_self _

def delta (D : ℝ → ℝ) (r q : ℝ) : ℝ :=
  D (r*q) + (1/r)*D (q/r) - (1+1/r)*D q

theorem affine_inverse (a b r q : ℝ) (hr : 0 < r) (hq : 0 < q) :
    delta (fun x => a + b/x) r q = 0 := by
  unfold delta
  field_simp
  <;> ring

/-- Four mixed terms between (-1,1) at (1,r) and (-√q,√q) at (q,rq).
For q=r, the coincident endpoints contribute zero when D 1 = 0. -/
def cross (D : ℝ → ℝ) (r q : ℝ) : ℝ :=
  -((-1) * (-Real.sqrt q) * D q + (-1) * Real.sqrt q * D (r*q) +
     1 * (-Real.sqrt q) * D (q/r) / r + 1 * Real.sqrt q * D (r*q/r) / r)

def T (D : ℝ → ℝ) (r : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then D r else cross D r (r^i) / 2

theorem T_zero (D : ℝ → ℝ) (r : ℝ) : T D r 0 = D r := by simp [T]

theorem polarization (D : ℝ → ℝ) {r : ℝ} (hr : 1 < r) {i : ℕ} (hi : 0 < i) :
    2*T D r i = Real.sqrt (r^i) * delta D r (r^i) := by
  have hr0 : 0 < r := by linarith
  have h : r*r^i/r = r^i := by rw [mul_comm r (r^i), mul_div_cancel_right₀ _ hr0.ne']
  rw [T, if_neg hi.ne', cross, h, delta]
  ring

def smooth (b e x : ℝ) : ℝ :=
  let u := 1 - 1/x
  b*u*(1-Real.log u) + e*(Real.log x-u)

def profile (b e : ℝ) (N : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  smooth b e x - ∑ n ∈ Finset.Icc 2 N, a n * hinge (n : ℝ) x

theorem profile_one (b e : ℝ) (N : ℕ) (a : ℕ → ℝ) : profile b e N a 1 = 0 := by
  have hz : (∑ n ∈ Finset.Icc 2 N, a n * hinge (n : ℝ) 1) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro n hn
    have h : 1 ≤ n := le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hn).1
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast h
    rw [hinge_zero zero_lt_one hn', mul_zero]
  simp [profile, smooth, hz]

theorem profile_lags (b e : ℝ) (N : ℕ) (a : ℕ → ℝ) {r : ℝ} (hr : 1 < r)
    {i : ℕ} (hi : 0 < i) :
    2 * T (profile b e N a) r i =
      Real.sqrt (r^i) * (delta (smooth b e) r (r^i) -
        ∑ n ∈ Finset.Icc 2 N, a n * lag r (n : ℝ) (r^i)) := by
  rw [polarization _ hr hi]
  apply congrArg (fun z : ℝ => Real.sqrt (r^i) * z)
  have hl : (∑ n ∈ Finset.Icc 2 N, a n * lag r (n : ℝ) (r^i)) =
      (∑ n ∈ Finset.Icc 2 N, a n * hinge (n : ℝ) (r*r^i)) +
      (1/r) * (∑ n ∈ Finset.Icc 2 N, a n * hinge (n : ℝ) (r^i/r)) -
      (1+1/r) * (∑ n ∈ Finset.Icc 2 N, a n * hinge (n : ℝ) (r^i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro n _
    unfold lag
    ring
  rw [hl]
  unfold delta profile
  ring

theorem support {r j : ℝ} (hr : 1 < r) (hj : 0 < j) {i : ℕ}
    (hi : lag r j (r^i) ≠ 0) : r^i/r < j ∧ j < r*r^i := by
  have hr0 : 0 < r := by linarith
  exact ⟨lt_of_not_ge (fun h => hi (lag_after hr hj h)),
    lt_of_not_ge (fun h => hi (lag_before hr (by positivity) h))⟩

/-- Every pair of active indices differs by at most one. -/
theorem adjacent {r j : ℝ} (hr : 1 < r) (hj : 0 < j) {i l : ℕ} (hil : i < l)
    (hi : lag r j (r^i) ≠ 0) (hl : lag r j (r^l) ≠ 0) : l = i+1 := by
  have hr0 : 0 < r := by linarith
  have hu := (support hr hj hi).2
  have hd := (support hr hj hl).1
  by_contra hn
  have h : r^(i+1+1) ≤ r^l := pow_le_pow_right₀ hr.le (by omega)
  rw [pow_succ, pow_succ' r i] at h
  exact (not_lt_of_ge ((le_div_iff₀ hr0).mpr h)) (hd.trans hu)

/-- A coefficient exactly on the mesh can affect only its own lag. -/
theorem mesh_node {r : ℝ} (hr : 1 < r) {i n : ℕ}
    (h : lag r (r^n) (r^i) ≠ 0) : i = n := by
  have hr0 : 0 < r := by linarith
  obtain ⟨hl,hu⟩ := support hr (pow_pos hr0 n) h
  by_contra hn
  rcases lt_or_gt_of_ne hn with h1|h1
  · rw [← pow_succ'] at hu
    exact (not_lt_of_ge (pow_le_pow_right₀ hr.le (Nat.succ_le_of_lt h1))) hu
  · have h2 : r^n ≤ r^i / r := by
      apply (le_div_iff₀ hr0).mpr
      rw [← pow_succ]
      exact pow_le_pow_right₀ hr.le (Nat.succ_le_of_lt h1)
    exact not_lt_of_ge h2 hl

def cosineTest (D : ℝ → ℝ) (r : ℝ) (M j : ℕ) : ℝ :=
  T D r 0 + 2 * ∑ i ∈ Finset.Ico 1 M,
    (1-(i : ℝ)/M) * T D r i * Real.cos (Real.pi * j * i / M)

end FRONTIER10B.C08
end
