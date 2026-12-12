import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
BX29. Consequences of the two fixed-rank edge asymptotics. The scalar
ratio limits are explicit hypotheses. The side of the nearer root is
encoded in the definitions of lower and upper.
-/
open Filter
open scoped Topology

noncomputable section
namespace KThetaAnchor.Parity

variable {d e : ℕ → ℝ} {r : ℝ}

/-- The consequences of (57) used for the interval argument. -/
structure Ratios (d e : ℕ → ℝ) (r : ℝ) : Prop where
  rate_pos : 0 < r
  rate_lt : r < 1
  pos : ∀ᶠ n in atTop, 0 < d n ∧ 0 < e n
  small : Tendsto (fun n => d n / e n) atTop (𝓝 0)
  near_ratio : Tendsto (fun n => d (n + 1) / d n) atTop (𝓝 r)
  far_ratio : Tendsto (fun n => e (n + 1) / e n) atTop (𝓝 r)

private theorem consecutive_quotient {f : ℕ → ℝ} {L : ℝ}
    (hf : Tendsto f atTop (𝓝 L)) (hL : L ≠ 0) :
    Tendsto (fun n => f (n+1) / f n) atTop (𝓝 1) := by
  have ht := (hf.comp (tendsto_add_atTop_nat 1)).div hf hL
  rw [div_self hL] at ht
  exact ht

private theorem scale_ratio :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have ht := hc.add tendsto_inv_atTop_nhds_zero_nat
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp
  <;> ring

/-- Two edge limits with any positive common scale s. The scale of §28
is √n exp(−κn), with the powers of eight absorbed into a and b. -/
theorem of_edge_limits {a b : ℝ} {s : ℕ → ℝ}
    (hr : 0 < r) (hr' : r < 1) (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ᶠ n in atTop, 0 < s n)
    (hsr : Tendsto (fun n => s (n+1) / s n) atTop (𝓝 r))
    (hd : Tendsto (fun n => d n / s n) atTop (𝓝 a))
    (he : Tendsto (fun n => e n / ((n : ℝ) * s n)) atTop (𝓝 b)) :
    Ratios d e r := by
  have hpos : ∀ᶠ n in atTop, 0 < d n ∧ 0 < e n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hs, hd.eventually (lt_mem_nhds ha),
      he.eventually (lt_mem_nhds hb)] with n hn hs₀ h₁ h₂
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have h₃ := (lt_div_iff₀ hs₀).mp h₁
    have h₄ := (lt_div_iff₀ (mul_pos hn' hs₀)).mp h₂
    simpa only [zero_mul] using And.intro h₃ h₄
  refine ⟨hr, hr', hpos, ?_, ?_, ?_⟩
  · have h := (hd.div he hb.ne').mul tendsto_inv_atTop_nhds_zero_nat
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ), hpos, hs] with n hn hnpos hs₀
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hep := hnpos.2
    change (d n / s n) / (e n / ((n : ℝ) * s n)) * (n : ℝ)⁻¹ = d n / e n
    field_simp
    <;> ring
  · have h := (consecutive_quotient hd ha.ne').mul hsr
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [hpos, hs, (tendsto_add_atTop_nat 1).eventually hs] with n hnpos hs₀ hs₁
    have hsn : 0 < s (n+1) := hs₁
    have hdpos := hnpos.1
    field_simp
    <;> ring
  · have h := ((consecutive_quotient he hb.ne').mul scale_ratio).mul hsr
    rw [one_mul, one_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ), hpos, hs,
      (tendsto_add_atTop_nat 1).eventually hs] with n hn hnpos hs₀ hs₁
    have hsn : 0 < s (n+1) := hs₁
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hep := hnpos.2
    rw [Nat.cast_add, Nat.cast_one]
    field_simp
    <;> ring

/-- At fixed lag the farther radius contracts by exactly the corresponding
power of the common ratio in the limit. -/
theorem far_shift (h : Ratios d e r) (k : ℕ) :
    Tendsto (fun n => e (n+k) / e n) atTop (𝓝 (r^k)) := by
  induction k with
  | zero =>
    rw [pow_zero]
    have ht : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    apply ht.congr'
    filter_upwards [h.pos] with n hn
    exact (div_self hn.2.ne').symm
  | succ k ih =>
    rw [pow_succ]
    apply (ih.mul (h.far_ratio.comp (tendsto_add_atTop_nat k))).congr'
    filter_upwards [(tendsto_add_atTop_nat k).eventually h.pos, h.pos] with n hk hn
    have hp : 0 < e (n+k) := hk.2
    have hp' := hn.2
    change e (n+k) / e n * (e (n+k+1) / e (n+k)) = e (n+k+1) / e n
    field_simp
    <;> ring

private theorem decreasing_tail (h : Ratios d e r) :
    ∀ᶠ n in atTop, (0 < d n ∧ d n < e n) ∧
      ∀ m : ℕ, n < m → 0 < d m ∧ d m < e m ∧ d m < d n ∧ e m < e n := by
  have hstep : ∀ᶠ n in atTop, 0 < d n ∧ d n < e n ∧
      d (n+1) < d n ∧ e (n+1) < e n := by
    filter_upwards [h.pos, h.small.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
      h.near_ratio.eventually (gt_mem_nhds h.rate_lt),
      h.far_ratio.eventually (gt_mem_nhds h.rate_lt)] with n hp hs hd he
    exact ⟨hp.1, (div_lt_one hp.2).mp hs, (div_lt_one hp.1).mp hd,
      (div_lt_one hp.2).mp he⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hstep
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro n hn
  refine ⟨⟨(hN n hn).1, (hN n hn).2.1⟩, ?_⟩
  intro m hm
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ m from hm)
  subst m
  clear hm
  induction i with
  | zero =>
    have hs := hN (n+1) (by omega)
    exact ⟨hs.1, hs.2.1, (hN n hn).2.2⟩
  | succ i ih =>
    have hs := hN (n+1+i) (by omega)
    have ht := hN (n+1+i+1) (by omega)
    exact ⟨ht.1, ht.2.1, hs.2.2.1.trans ih.2.2.1, hs.2.2.2.trans ih.2.2.2⟩

/-- Odd orders have the nearer root on the left. -/
def lower (β : ℝ) (d e : ℕ → ℝ) (n : ℕ) : ℝ :=
  β - (if n % 2 = 0 then e n else d n)

def upper (β : ℝ) (d e : ℕ → ℝ) (n : ℕ) : ℝ :=
  β + (if n % 2 = 0 then d n else e n)

def bracket (β : ℝ) (d e : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  Set.Ioo (lower β d e n) (upper β d e n)

def closedBracket (β : ℝ) (d e : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  Set.Icc (lower β d e n) (upper β d e n)

def pair (β : ℝ) (d e : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  bracket β d e n ∩ bracket β d e (n+1)

/-- BX29, (58), with one common lower cutoff for every positive even jump. -/
theorem even_nesting (β : ℝ) (h : Ratios d e r) :
    ∀ᶠ n in atTop, ∀ k : ℕ, 0 < k →
      closedBracket β d e (n+2*k) ⊆ bracket β d e n := by
  filter_upwards [decreasing_tail h] with n hn
  intro k hk x hx
  obtain ⟨_, _, hd, he⟩ := hn.2 (n+2*k) (by omega)
  change lower β d e (n+2*k) ≤ x ∧ x ≤ upper β d e (n+2*k) at hx
  change lower β d e n < x ∧ x < upper β d e n
  have hp : (n+2*k)%2 = n%2 := by omega
  by_cases hn' : n%2 = 0 <;>
    simp only [lower, upper, hp, hn', if_true, if_false] at hx ⊢ <;>
    constructor <;> linarith

def Cross (a b c d : ℝ) : Prop :=
  (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)

/-- Fixed positive odd jumps cross, with a cutoff allowed to depend on k. -/
theorem odd_crossing (β : ℝ) (h : Ratios d e r) (k : ℕ) (hk : k % 2 = 1) :
    ∀ᶠ n in atTop, Cross (lower β d e n) (upper β d e n)
      (lower β d e (n+k)) (upper β d e (n+k)) := by
  have hr : 0 < r^k := pow_pos h.rate_pos k
  filter_upwards [decreasing_tail h, h.small.eventually (gt_mem_nhds
      (show 0 < r^k/2 by linarith)), (far_shift h k).eventually
      (lt_mem_nhds (show r^k/2 < r^k by linarith))] with n hn h₁ h₂
  have hp := hn.1.1.trans hn.1.2
  have hfar : d n < e (n+k) :=
    lt_trans ((div_lt_iff₀ hp).mp h₁) ((lt_div_iff₀ hp).mp h₂)
  obtain ⟨hpos, _, hd, he⟩ := hn.2 (n+k) (by omega)
  have hdn := hn.1.1
  have hgap := hn.1.2
  by_cases hn' : n%2 = 0
  · have hm : (n+k)%2 ≠ 0 := by omega
    left
    simp only [lower, upper, hn', hm, if_true, if_false]
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hm : (n+k)%2 = 0 := by omega
    right
    simp only [lower, upper, hn', hm, if_true, if_false]
    exact ⟨by linarith, by linarith, by linarith⟩

private theorem cross_obstruction {a b c d : ℝ} (h : Cross a b c d) :
    ¬ Set.Icc c d ⊆ Set.Ioo a b := by
  intro hsub
  rcases h with ⟨_, hcb, hbd⟩ | ⟨hca, had, _⟩
  · have hm : d ∈ Set.Ioo a b := hsub ⟨(hcb.trans hbd).le, le_rfl⟩
    exact (not_lt_of_ge hbd.le) hm.2
  · have hm : c ∈ Set.Ioo a b := hsub ⟨le_rfl, (hca.trans had).le⟩
    exact (not_lt_of_ge hca.le) hm.1

/-- Among fixed positive increments the successful ones are exactly the even ones. -/
theorem fixed_jump_iff_even (β : ℝ) (h : Ratios d e r) (k : ℕ) (hk : 0 < k) :
    (∀ᶠ n in atTop, closedBracket β d e (n+k) ⊆ bracket β d e n) ↔ k % 2 = 0 := by
  constructor
  · intro hn
    by_contra hodd
    obtain ⟨n, hsub, hc⟩ := (hn.and (odd_crossing β h k (by omega))).exists
    exact cross_obstruction hc hsub
  · intro heven
    filter_upwards [even_nesting β h] with n hn
    have hstep := hn (k/2) (by omega)
    rw [show 2*(k/2) = k by omega] at hstep
    exact hstep

/-- For consecutive intervals the crossing leaves exactly one endpoint
of the second closed interval in the first open interval. -/
private theorem cross_endpoint {a b c d : ℝ} (h : Cross a b c d) :
    ∃ x : ℝ, x ∈ Set.Icc c d ∧ x ∈ Set.Ioo a b ∧ x ∉ Set.Ioo c d := by
  rcases h with ⟨hac, hcb, hbd⟩ | ⟨hca, had, hdb⟩
  · exact ⟨c, ⟨le_rfl, (hcb.trans hbd).le⟩, ⟨hac, hcb⟩, fun hx => lt_irrefl _ hx.1⟩
  · exact ⟨d, ⟨(hca.trans had).le, le_rfl⟩, ⟨had, hdb⟩, fun hx => lt_irrefl _ hx.2⟩

/-- A unit step is strictly decreasing on intersections of consecutive
brackets, the positivity region for the two-block direct sum. -/
theorem paired_step (β : ℝ) (h : Ratios d e r) :
    ∀ᶠ n in atTop, pair β d e (n+1) ⊂ pair β d e n := by
  filter_upwards [even_nesting β h,
    (tendsto_add_atTop_nat 1).eventually (odd_crossing β h 1 (by decide))] with n hn hc
  have hsub : closedBracket β d e (n+1+1) ⊆ bracket β d e n := hn 1 (by decide)
  have hc' : Cross (lower β d e (n+1)) (upper β d e (n+1))
      (lower β d e (n+1+1)) (upper β d e (n+1+1)) := hc
  obtain ⟨x, hcl, hopen, hout⟩ := cross_endpoint hc'
  constructor
  · intro y hy
    have hy' : y ∈ bracket β d e (n+1+1) := hy.2
    exact ⟨hsub ⟨hy'.1.le, hy'.2.le⟩, hy.1⟩
  · intro hrev
    have hm : x ∈ pair β d e (n+1) := hrev ⟨hsub hcl, hopen⟩
    exact hout hm.2

end KThetaAnchor.Parity
end
