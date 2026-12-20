import AttackOnTPC.RHTPC.ReverseProof.Spine.DiskPoles
import AttackOnTPC.RHTPC.ReverseProof.Spine.PoleGeometry
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# From local simple poles to a finite partial fraction expansion

The coordinate is w ↦ s - r w. At a pole z the function F takes the
value of its regular part. This is compatible with division by zero
in the pointwise formula for removing the principal part.
-/

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology NNReal

namespace AttackOnTPC.RHTPC

def LocalPoles (v : ℕ → ℂ) (s : ℂ) (r : ℝ) : Prop :=
  ∃ F A : ℂ → ℂ,
    (∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n : ℕ => z ^ n * v n) (F z)) ∧
    ∀ z : ℂ, 1/2 < (s - (r : ℂ)*z).re →
      (s - (r : ℂ)*z ∉ rightZeros → AnalyticAt ℂ F z) ∧
      (s - (r : ℂ)*z ∈ rightZeros → A z⁻¹ ≠ 0 ∧
        AnalyticAt ℂ (fun w => F w - A z⁻¹ / (1 - z⁻¹*w)) z)

private theorem local_fractions_diff (T : Finset ℂ) (A : ℂ → ℂ) (z : ℂ) (h : z⁻¹ ∉ T) :
    DifferentiableAt ℂ (fun w : ℂ => ∑ p ∈ T, A p / (1 - p*w)) z := by
  refine DifferentiableAt.fun_sum (u := T) (A := fun p w : ℂ => A p / (1 - p*w)) ?_
  intro p hp
  have hn : 1 - p*z ≠ 0 := by
    intro he
    have hm : p*z = 1 := (sub_eq_zero.mp he).symm
    have hz : z ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at hm
      exact zero_ne_one hm
    have hpz : p = z⁻¹ := ((eq_div_iff hz).mpr hm).trans (one_div z)
    rw [hpz] at hp
    exact h hp
  have hc : DifferentiableAt ℂ (fun _ : ℂ => A p) z := differentiableAt_const _
  have hd : DifferentiableAt ℂ (fun w : ℂ => 1 - p*w) z := by fun_prop
  exact hc.div hd hn

theorem LocalPoles.disk {v : ℕ → ℂ} {s : ℂ} {r : ℝ}
    (h : LocalPoles v s r) (hs : 1 < s.re) (hr : 0 < r) (hr' : r < s.re - 1/2) :
    HasDiskPoles v s r := by
  classical
  obtain ⟨F,A,hv,hlocal⟩ := h
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let T := (rightZeros_disk_finite s r).toFinset.image (fun z => (r : ℂ) / (s - z))
  have hT : ∀ p : ℂ, p ∈ T ↔ ∃ z ∈ rightZeros, ‖s - z‖ ≤ r ∧ p = (r : ℂ) / (s - z) := by
    intro p
    simp only [T, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z,⟨hz,hle⟩,he⟩
      exact ⟨z,hz,hle,he.symm⟩
    · rintro ⟨z,hz,hle,he⟩
      exact ⟨z,⟨hz,hle⟩,he.symm⟩
  have hcoord : ∀ p ∈ T, s - (r : ℂ)*p⁻¹ ∈ rightZeros := by
    intro p hp
    obtain ⟨z,hz,_,he⟩ := (hT p).mp hp
    rw [he, inv_div, mul_div_cancel₀ _ hr0, sub_sub_cancel]
    exact hz
  have hA : ∀ p ∈ T, A p ≠ 0 := by
    intro p hp
    have hzero := hcoord p hp
    simpa only [inv_inv] using ((hlocal p⁻¹ hzero.1).2 hzero).1
  obtain ⟨q,hrq,hq,hgap⟩ := exists_pole_annulus (Z := rightZeros) (s := s)
    hr' (fun x _ => rightZeros_disk_finite s x)
  let R : ℝ≥0 := ⟨q / r, (div_pos (hr.trans hrq) hr).le⟩
  have hR : 1 < R := by
    change (1 : ℝ) < q / r
    exact (one_lt_div hr).mpr hrq
  refine ⟨T,A,hT,hA,(fun w => F w - ∑ p ∈ T, A p / (1 - p*w)),R,hR,?_,?_⟩
  · intro z hz
    have hz' : ‖z‖ ≤ q / r := by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      exact hz
    have hn : ‖s - (s - (r : ℂ)*z)‖ ≤ q := by
      rw [sub_sub_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm]
      exact (le_div_iff₀ hr).mp hz'
    have hhalf : 1/2 < (s - (r : ℂ)*z).re := by
      have ht := (Complex.re_le_norm (s - (s - (r : ℂ)*z))).trans hn
      rw [Complex.sub_re] at ht
      linarith only [ht,hq]
    by_cases hzero : s - (r : ℂ)*z ∈ rightZeros
    · have hz0 : z ≠ 0 := by
        intro he
        rw [he,mul_zero,sub_zero] at hzero
        exact (rightZeros_re_lt s hzero).not_ge hs.le
      have hp : z⁻¹ ∈ T := by
        refine (hT _).mpr ⟨_,hzero,le_of_not_gt (fun hlt => (hgap _ hzero hlt).not_ge hn),?_⟩
        rw [sub_sub_cancel]
        apply (eq_div_iff (mul_ne_zero hr0 hz0)).mpr
        rw [mul_left_comm, inv_mul_cancel₀ hz0, mul_one]
      have heq : (fun w : ℂ => F w - ∑ p ∈ T, A p / (1 - p*w)) =
          fun w => (F w - A z⁻¹ / (1 - z⁻¹*w)) -
            ∑ p ∈ T.erase z⁻¹, A p / (1 - p*w) := by
        funext w
        rw [← Finset.add_sum_erase T (fun p => A p / (1 - p*w)) hp, sub_add_eq_sub_sub]
      rw [heq]
      have ha := ((hlocal z hhalf).2 hzero).2
      have hd := local_fractions_diff (T.erase z⁻¹) A z (by simp)
      exact (ha.differentiableAt.sub hd).differentiableWithinAt
    · have hp : z⁻¹ ∉ T := by
        intro hm
        exact hzero (by simpa only [inv_inv] using hcoord z⁻¹ hm)
      have ha := (hlocal z hhalf).1 hzero
      exact (ha.differentiableAt.sub (local_fractions_diff T A z hp)).differentiableWithinAt
  · simpa only [sub_add_cancel] using hv

end AttackOnTPC.RHTPC
