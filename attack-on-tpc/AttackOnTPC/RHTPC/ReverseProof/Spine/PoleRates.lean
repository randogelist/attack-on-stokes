import AttackOnTPC.RHTPC.ReverseProof.Spine.PoleWindow
import AttackOnTPC.RHTPC.ReverseProof.Spine.RealRecurrence

/-!
# Recover exponential separation of the actual packet coefficients

At scale q = r/b, each fixed window of the differentiated series carries
mass. The two linear factors of J cost two indices, and the derivative
costs one linear factor.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

def rescaledCoeff (q : ℝ) (u : ℕ → ℂ) (n : ℕ) : ℂ := (q : ℂ)^n * u n

/-- Coefficients of d/dz [(s-rz)(s+1-rz) ∑ u_n z^n]. -/
def derivativeRow (s : ℂ) (r : ℝ) (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => s*(s+1)*u 1 - (r:ℂ)*(2*s+1)*u 0
  | n+1 => poleRow s r u n

private theorem linStep_bound (s : ℂ) {r M : ℝ} (hr : 0 < r)
    {u : ℕ → ℂ} {n : ℕ} (h0 : ‖u n‖ ≤ M) (h1 : ‖u (n+1)‖ ≤ M) :
    ‖linStep s r u n‖ ≤ (‖s‖ + r) * M := by
  unfold linStep
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    (mul_le_mul_of_nonneg_left h0 hr.le)

private theorem local_row_bound (s : ℂ) {r M : ℝ} (hr : 0 < r)
    {u : ℕ → ℂ} {m : ℕ}
    (hu : ∀ i : ℕ, m ≤ i → i ≤ m+2 → ‖u i‖ ≤ M) :
    ‖poleRow s r u m‖ ≤ ((m : ℝ) + 2) * ((‖s‖+r) * ((‖s+1‖+r) * M)) := by
  have hn : ‖(m : ℂ) + 2‖ = (m : ℝ) + 2 := by
    rw [show (m : ℂ) + 2 = (((m : ℝ) + 2 : ℝ) : ℂ) by simp,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hw (i : ℕ) (hl : m ≤ i) (hh : i ≤ m+1) :
      ‖linStep (s+1) r u i‖ ≤ (‖s+1‖+r) * M :=
    linStep_bound (s+1) hr (hu i hl (by omega)) (hu (i+1) (by omega) (by omega))
  rw [poleRow, norm_mul, hn]
  exact mul_le_mul_of_nonneg_left
    (linStep_bound s hr (hw m le_rfl (by omega)) (hw (m+1) (by omega) le_rfl))
    (by positivity)

private theorem row_decay {x : ℝ} (hx : 0 < x) (h1 : x < 1) (C D : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ) + D) * (C * x^n)) atTop (𝓝 0) := by
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx.le]
  have hlin : Tendsto (fun n : ℕ => (n:ℝ) * x^n) atTop (𝓝 0) := by
    simpa only [pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).tendsto_atTop_zero
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hx.le h1
  have hlim := (hlin.add (hpow.const_mul D)).const_mul C
  rw [mul_zero,add_zero,mul_zero] at hlim
  refine hlim.congr fun n => ?_
  ring

theorem pole_row_growth {s : ℂ} {r q G : ℝ} {u : ℕ → ℂ}
    (hr : 0 < r) (hq : 0 < q) (hq1 : q < 1) (hG : 0 < G) (hgap : q*G < 1)
    (h : DiskFractions (derivativeRow s r (rescaledCoeff q u))) :
    ∀ᶠ k : ℕ in atTop, ∃ i : ℕ, i ≤ k ∧ G^k ≤ ‖u i‖ := by
  obtain ⟨d,ε,hε,hw'⟩ := h.window
  have hw : ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, n ≤ m ∧ m ≤ n + d ∧
      ε ≤ ‖poleRow s r (rescaledCoeff q u) m‖ := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 hw'
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨j,hj,hj',he⟩ := hN (n+1) (by omega)
    cases j with
    | zero => omega
    | succ i => exact ⟨i,by omega,by omega,he⟩
  let C := (‖s‖+r) * (‖s+1‖+r) * G^(d+2)
  have ht := row_decay (mul_pos hq hG) hgap C ((d:ℝ)+2)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hw.and ((tendsto_order.1 ht).2 ε hε))
  filter_upwards [eventually_ge_atTop (N+d+2)] with k hk
  let n := k - (d+2)
  have hn : N ≤ n := by unfold n; omega
  have he : k = n + (d+2) := by unfold n; omega
  obtain ⟨⟨m,hm,hmax,hbig⟩,hsmall⟩ := hN n hn
  change ((n:ℝ) + ((d:ℝ)+2)) * (C * (q*G)^n) < ε at hsmall
  by_contra! hbad
  have hu : ∀ i : ℕ, m ≤ i → i ≤ m+2 →
      ‖rescaledCoeff q u i‖ ≤ q^n * G^k := by
    intro i hi hi'
    rw [rescaledCoeff, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq.le]
    exact mul_le_mul (pow_le_pow_of_le_one hq.le hq1.le (hm.trans hi))
      (hbad i (by omega)).le (norm_nonneg _) (by positivity)
  have hmn : (m:ℝ) ≤ (n:ℝ) + (d:ℝ) := by exact_mod_cast hmax
  apply hsmall.not_ge
  refine (hbig.trans (local_row_bound s hr hu)).trans ?_
  calc
    _ ≤ ((n:ℝ) + ((d:ℝ)+2)) * ((‖s‖+r) * ((‖s+1‖+r) * (q^n * G^k))) :=
      mul_le_mul_of_nonneg_right (by linarith only [hmn]) (by positivity)
    _ = _ := by
      unfold C
      rw [he, pow_add, mul_pow]
      ring

theorem real_row_bound {s : ℂ} {r b L : ℝ} {u : ℕ → ℂ}
    (hr : 0 < r) (hb : 0 < b) (hs : r < ‖s‖) (hs' : r < ‖s+1‖)
    (hL : b/r < L)
    (h : UnitContinuation (derivativeRow s r (rescaledCoeff (r/b) u))) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, ‖u n‖ ≤ D * L^n := by
  obtain ⟨K,hK,hv⟩ := h.norm_bound
  obtain ⟨D,hD,hu⟩ := bounded_of_poleRow (u := rescaledCoeff (r/b) u)
    hr hs hs' ⟨K,hK,fun n => hv (n+1)⟩
  refine ⟨D,hD,fun n => ?_⟩
  have hn := hu n
  have hq := div_pos hr hb
  rw [rescaledCoeff, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hq.le, mul_comm] at hn
  have hle := (le_div_iff₀ (pow_pos hq n)).mpr hn
  rw [div_eq_mul_inv D, ← inv_pow, inv_div] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_pos hb hr).le hL.le n) hD.le)

end AttackOnTPC.RHTPC
