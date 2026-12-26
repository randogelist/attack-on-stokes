import Mathlib

/-!
R05 T4. Local inversion of the isolated Gaussian from (47).
The analytic input is a bound on the two shifted readings, a vanishing
error in the central reading and convergence of the kernel normalization.
-/

set_option autoImplicit false

namespace RHRedPrimeRoot.RRProfile.BX25

open Filter
open scoped Topology

noncomputable section

def gaussian (A T γ t : ℝ) : ℝ := A * Real.exp (-2 * T * (γ - t) ^ 2)

def center (T t δ u v : ℝ) : ℝ :=
  t + Real.log (u / v) / (8 * T * δ)

theorem gaussian_center (A T γ t δ : ℝ) (ha : A ≠ 0) (ht : T ≠ 0) (hd : δ ≠ 0) :
    t + Real.log (gaussian A T γ (t + δ) / gaussian A T γ (t - δ)) /
      (8 * T * δ) = γ := by
  unfold gaussian
  rw [mul_div_mul_left _ _ ha, ← Real.exp_sub, Real.log_exp]
  field_simp [ht, hd] <;> ring

private theorem log_one_side {x y b ε : ℝ} (hb : 0 < b) (hx : b ≤ x)
    (hy : b ≤ y) (he : 0 ≤ ε) (hd : x - y ≤ ε) :
    Real.log x - Real.log y ≤ ε / b := by
  have x0 := hb.trans_le hx
  have y0 := hb.trans_le hy
  calc
    Real.log x - Real.log y ≤ (x - y) / y := by
      rw [← Real.log_div x0.ne' y0.ne', sub_div, div_self y0.ne']
      exact Real.log_le_sub_one_of_pos (div_pos x0 y0)
    _ ≤ ε / y := div_le_div_of_nonneg_right hd y0.le
    _ ≤ ε / b := div_le_div_of_nonneg_left he hb hy

theorem log_error {x y b ε : ℝ} (hb : 0 < b) (hx : b ≤ x)
    (hy : b ≤ y) (hd : |x - y| ≤ ε) :
    |Real.log x - Real.log y| ≤ ε / b := by
  have he := (abs_nonneg _).trans hd
  obtain ⟨hl, hu⟩ := abs_le.mp hd
  refine abs_le.mpr ⟨?_, log_one_side hb hx hy he hu⟩
  have h := log_one_side hb hy hx he (by linarith : y - x ≤ ε)
  linarith

/-- A common lower bound b for the two true and two measured amplitudes
converts absolute errors into an explicit error on the recovered center. -/
theorem center_error {A T γ t δ u v b ε : ℝ} (ha : A ≠ 0)
    (ht : 0 < T) (hd : 0 < δ) (hb : 0 < b)
    (hu : b ≤ u) (hv : b ≤ v)
    (hp : b ≤ gaussian A T γ (t + δ)) (hm : b ≤ gaussian A T γ (t - δ))
    (hup : |u - gaussian A T γ (t + δ)| ≤ ε)
    (hvm : |v - gaussian A T γ (t - δ)| ≤ ε) :
    |center T t δ u v - γ| ≤ (2 * (ε / b)) / (8 * T * δ) := by
  have h₁ := abs_le.mp (log_error hb hu hp hup)
  have h₂ := abs_le.mp (log_error hb hv hm hvm)
  have hlog : |Real.log (u / v) -
      Real.log (gaussian A T γ (t + δ) / gaussian A T γ (t - δ))| ≤ 2 * (ε / b) := by
    rw [Real.log_div (hb.trans_le hu).ne' (hb.trans_le hv).ne',
      Real.log_div (hb.trans_le hp).ne' (hb.trans_le hm).ne', abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hid : center T t δ u v - γ = (Real.log (u / v) -
      Real.log (gaussian A T γ (t + δ) / gaussian A T γ (t - δ))) / (8 * T * δ) := by
    unfold center
    rw [sub_div]
    linarith only [gaussian_center A T γ t δ ha ht.ne' hd.ne']
  have hd0 : 0 < 8 * T * δ := by positivity
  rw [hid, abs_div, abs_of_pos hd0]
  exact div_le_div_of_nonneg_right hlog hd0.le

/-- This is the sampling scale in (47). -/
def estimate (T t u v : ℝ) : ℝ := center T t (1 / Real.sqrt T) u v

def Readings (A T γ t u v b ε : ℝ) : Prop :=
  b ≤ u ∧ b ≤ v ∧
  b ≤ gaussian A T γ (t + 1 / Real.sqrt T) ∧
  b ≤ gaussian A T γ (t - 1 / Real.sqrt T) ∧
  |u - gaussian A T γ (t + 1 / Real.sqrt T)| ≤ ε ∧
  |v - gaussian A T γ (t - 1 / Real.sqrt T)| ≤ ε

theorem scaled_center_error {A T γ t u v b ε : ℝ}
    (ha : A ≠ 0) (ht : 0 < T) (hb : 0 < b)
    (hr : Readings A T γ t u v b ε) :
    |Real.sqrt T * (estimate T t u v - γ)| ≤ ε / (4 * b) := by
  obtain ⟨hu, hv, hp, hm, hup, hvm⟩ := hr
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 ht
  have hd : 0 < 1 / Real.sqrt T := by positivity
  have he := center_error ha ht hd hb hu hv hp hm hup hvm
  rw [abs_mul, abs_of_pos hs, estimate]
  refine (mul_le_mul_of_nonneg_left he hs.le).trans_eq ?_
  have hden : 8 * T * (1 / Real.sqrt T) = 8 * Real.sqrt T := by
    field_simp <;> nlinarith only [Real.sq_sqrt ht.le]
  rw [hden]
  field_simp <;> ring

/-- Nearest integer with ties upward. The strict half-unit neighborhood
used below makes the tie convention irrelevant. -/
def nearest (x : ℝ) : ℤ := ⌊x + 1 / 2⌋

theorem nearest_eventually {m : ℤ} {x : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 (m : ℝ))) :
    ∀ᶠ n in atTop, nearest (x n) = m := by
  filter_upwards [Metric.tendsto_nhds.mp hx (1 / 2) (by norm_num)] with n hn
  rw [Real.dist_eq, abs_lt] at hn
  unfold nearest
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith [hn.1, hn.2]

private theorem bounded_mul_zero {f g : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ n in atTop, |f n| ≤ C) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n => f n * g n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  have hc : 0 < |C| + 1 := by positivity
  filter_upwards [hf, Metric.tendsto_nhds.mp hg (ε / (|C| + 1)) (div_pos he hc)]
    with n hn hk
  rw [Real.dist_eq, sub_zero] at hk
  rw [Real.dist_eq, sub_zero, abs_mul]
  have hu : |f n| ≤ |C| + 1 := by linarith [le_abs_self C]
  exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans_lt
    (by simpa only [mul_comm] using (lt_div_iff₀ hc).mp hk)

/-- Both offsets are measured in units of 1/√T. A bounded true offset
and a vanishing scaled center error suffice, even when neither offset
converges. This covers a different kept grid point at each depth. -/
theorem peak_limit {m K L : ℝ} {a b signal kernel : ℕ → ℝ}
    (hk : K ≠ 0)
    (ha : ∀ᶠ n in atTop, |a n| ≤ L)
    (hd : Tendsto (fun n => b n - a n) atTop (𝓝 0))
    (hz : Tendsto (fun n => signal n - m * K * Real.exp (-2 * a n ^ 2)) atTop (𝓝 0))
    (hker : Tendsto kernel atTop (𝓝 K)) :
    Tendsto (fun n => Real.exp (2 * b n ^ 2) * signal n / kernel n) atTop (𝓝 m) := by
  have hb : ∀ᶠ n in atTop, |b n| ≤ L + 1 := by
    filter_upwards [ha, Metric.tendsto_nhds.mp hd 1 zero_lt_one] with n hn he
    rw [Real.dist_eq, sub_zero, abs_lt] at he
    rw [abs_le] at hn ⊢
    constructor <;> linarith [he.1, he.2, hn.1, hn.2]
  have hp : ∀ᶠ n in atTop, |2 * (b n + a n)| ≤ 2 * (L + 1 + L) := by
    filter_upwards [ha, hb] with n hn hm
    rw [abs_le] at hn hm ⊢
    constructor <;> linarith [hn.1, hn.2, hm.1, hm.2]
  have hdiff : Tendsto (fun n => 2 * (b n ^ 2 - a n ^ 2)) atTop (𝓝 0) := by
    have heq : (fun n => 2 * (b n ^ 2 - a n ^ 2)) =
        (fun n => 2 * (b n + a n) * (b n - a n)) := by
      funext n
      ring
    rw [heq]
    exact bounded_mul_zero hp hd
  have hexp : Tendsto (fun n => Real.exp (2 * (b n ^ 2 - a n ^ 2))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hdiff
  have he : ∀ᶠ n in atTop, |Real.exp (2 * b n ^ 2)| ≤ Real.exp (2 * (L + 1) ^ 2) := by
    filter_upwards [hb] with n hn
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have hs : b n ^ 2 ≤ (L + 1) ^ 2 := sq_le_sq.mpr (hn.trans (le_abs_self _))
    exact mul_le_mul_of_nonneg_left hs (by norm_num)
  have hnoise := bounded_mul_zero he hz
  have hc : Tendsto (fun _ : ℕ => m * K) atTop (𝓝 (m * K)) := tendsto_const_nhds
  have hmain := (hc.mul hexp).add hnoise
  have heq : (fun n => Real.exp (2 * b n ^ 2) * signal n) =
      fun n => m * K * Real.exp (2 * (b n ^ 2 - a n ^ 2)) +
          Real.exp (2 * b n ^ 2) * (signal n - m * K * Real.exp (-2 * a n ^ 2)) := by
    funext n
    rw [show 2 * (b n ^ 2 - a n ^ 2) = 2 * b n ^ 2 + -2 * a n ^ 2 by ring, Real.exp_add]
    ring
  have hnum : Tendsto (fun n => Real.exp (2 * b n ^ 2) * signal n) atTop (𝓝 (m * K)) := by
    rw [heq]
    simpa only [mul_one, add_zero] using hmain
  simpa only [mul_div_cancel_right₀ m hk] using hnum.div hker hk

end

end RHRedPrimeRoot.RRProfile.BX25
