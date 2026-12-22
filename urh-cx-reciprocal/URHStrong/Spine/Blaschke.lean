import URHStrong.Spine.BlaschkeSchwarz

/-!
Quantitative decay on a disk with center on the line Re z = 6.
Removing the zero with index n costs the ratio (n+K)/(n+1+K).
The induction telescopes before taking any limit.
-/
set_option autoImplicit false
noncomputable section

namespace URHStrong
open Metric

namespace Blaschke

private theorem ratio (N D t B : ℝ) (hd : 0 < D) (ht : 1 ≤ t)
    (hgap : 4*t ≤ D^2 - N^2) (hb : D ≤ t+B) :
    (t+B^2)*(N/D) ≤ t+B^2-1 := by
  have ht0 : 0 < t := by linarith
  have hsq : D^2 ≤ 2*t*(t+B^2) := by
    have h := pow_le_pow_left₀ hd.le hb 2
    linarith only [h, sq_nonneg (t-B), mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg B)]
  have hp : 0 ≤ t+B^2 := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hd]
  apply le_of_mul_le_mul_left _ (show 0 < 2*D by positivity)
  linarith only [hsq, mul_le_mul_of_nonneg_left hgap hp,
    mul_nonneg hp (sq_nonneg (D-N))]

def K (c : ℂ) : ℝ := (‖c - 4‖ + 1)^2 + 1

theorem K_pos (c : ℂ) : 0 < K c := by unfold K; positivity

private theorem disk_re {c z : ℂ} (hc : c.re = 6) (hz : z ∈ closedBall c 1) :
    5 ≤ z.re := by
  have hd : ‖z - c‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hr := (abs_le.mp ((Complex.abs_re_le_norm (z-c)).trans hd)).1
  rw [Complex.sub_re, hc] at hr
  linarith only [hr]

private theorem disk_norm {c z : ℂ} (hz : z ∈ closedBall c 1) :
    ‖z - 4‖ ≤ ‖c - 4‖ + 1 := by
  have hd : ‖z - c‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hz
  calc
    _ = ‖(c-4) + (z-c)‖ := by rw [show (c-4) + (z-c) = z-4 by ring]
    _ ≤ ‖c-4‖ + ‖z-c‖ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl hd

private theorem step {c z : ℂ} (hc : c.re = 6) (hz : z ∈ closedBall c 1) (n : ℕ) :
    ((↑(n+1) : ℝ) + K c) * ‖SchwarzFactor.toDisk 4 (6 + (n:ℝ)) z‖ ≤
      (n:ℝ) + K c := by
  let u := 6 + (n:ℝ)
  let B := ‖c - 4‖ + 1
  let D := z + (u:ℂ) - 2 * ((4:ℝ) : ℂ)
  have ht : 1 ≤ u - 4 := by unfold u; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu : 4 < u := by linarith
  have h5 := disk_re hc hz
  have hd : 0 < ‖D‖ := norm_pos_iff.mpr (SchwarzFactor.denom_ne hu (by linarith : 4 < z.re))
  have hg : 4 * (u-4) ≤ ‖D‖^2 - ‖z-(u:ℂ)‖^2 := by
    unfold D
    rw [SchwarzFactor.gap]
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hu.le)
  have hb : ‖D‖ ≤ (u-4) + B := by
    have e : D = ((u-4 : ℝ) : ℂ) + (z-4) := by
      unfold D
      push_cast
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_of_nonneg (sub_nonneg.mpr hu.le)]
    exact add_le_add le_rfl (disk_norm hz)
  have h := ratio _ _ _ _ hd ht hg hb
  have h₁ : (↑(n+1) : ℝ) + K c = u-4 + B^2 := by
    unfold u K B
    push_cast
    ring
  have h₂ : (n:ℝ) + K c = u-4 + B^2 - 1 := by unfold u K B; ring
  rw [h₁, h₂, SchwarzFactor.toDisk, norm_div]
  exact h

private theorem node_eq (n : ℕ) : node n = ((6 + (n:ℝ) : ℝ) : ℂ) := by
  simp [node]

private theorem node_re (n : ℕ) : 4 < (node n).re := by
  rw [node_eq, Complex.ofReal_re]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem node_ne {i n : ℕ} (hi : i < n) :
    node i ≠ ((6 + (n:ℝ) : ℝ) : ℂ) := by
  intro e
  have he := congrArg Complex.re e
  rw [node_eq, Complex.ofReal_re, Complex.ofReal_re] at he
  have hlt : (i : ℝ) < n := by exact_mod_cast hi
  linarith only [he, hlt]

theorem decay (c : ℂ) (hc : c.re = 6) (f : ℂ → ℂ) (d : ℕ) (M : ℝ)
    (hd : DifferentiableOn ℂ f {z : ℂ | 4 < z.re})
    (hb : ∀ z : ℂ, 4 < z.re → ‖f z‖ ≤ M)
    (hz : ∀ i : ℕ, i < d → f (node i) = 0)
    (z : ℂ) (hzc : z ∈ closedBall c 1) :
    ((d:ℝ) + K c) * ‖f z‖ ≤ K c * M := by
  have hk := K_pos c
  have h4 : 4 < z.re := by linarith only [disk_re hc hzc]
  induction d generalizing f with
  | zero =>
    rw [Nat.cast_zero, zero_add]
    exact mul_le_mul_of_nonneg_left (hb z h4) hk.le
  | succ n ih =>
    let u := 6 + (n:ℝ)
    have hu : 4 < u := by unfold u; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hn : f (u:ℂ) = 0 := by
      have h := hz n (Nat.lt_succ_self _)
      rw [node_eq n] at h
      exact h
    obtain ⟨g, gd, gb, ge⟩ := half_schwarz 4 u hu f M hd hb hn
    have gz (i : ℕ) (hi : i < n) : g (node i) = 0 := by
      have h := hz i (Nat.lt_succ_of_lt hi)
      rw [ge (node i) (node_re i)] at h
      exact (mul_eq_zero.mp h).resolve_left (div_ne_zero (sub_ne_zero.mpr (node_ne hi))
        (SchwarzFactor.denom_ne hu (node_re i)))
    rw [ge z h4, norm_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (step hc hzc n) (norm_nonneg (g z))).trans
      (ih g gd gb gz)

end Blaschke

theorem zeros_decay (c : ℂ) (hc : c.re = 6) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℂ → ℂ) (d : ℕ) (M : ℝ), 0 ≤ M →
      DifferentiableOn ℂ f {z : ℂ | 4 < z.re} →
      (∀ z : ℂ, 4 < z.re → ‖f z‖ ≤ M) →
      (∀ i : ℕ, i < d → f (node i) = 0) →
      ∀ z ∈ Metric.closedBall c 1, (d:ℝ) * ‖f z‖ ≤ K * M := by
  refine ⟨Blaschke.K c, Blaschke.K_pos c, ?_⟩
  intro f d M _ hd hb hz z hzc
  exact (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (Blaschke.K_pos c).le) (norm_nonneg (f z))).trans
      (Blaschke.decay c hc f d M hd hb hz z hzc)

end URHStrong
end
