import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Kernel
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Model

/-!
# WX-05. Accuracy of the finite Taylor approximation near the line

A geometric error estimate for values and first derivatives, local at
each height, implies the scaled bounds used near a zero of any finite
order. No lower bound on the distance between distinct zeros is needed.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology

def axisPoint (t : ℝ) : ℂ := ⟨1/2, t⟩

theorem axis_mem (t : ℝ) : axisPoint t ∈ strip := by
  change 0 < (1 : ℝ)/2 ∧ (1 : ℝ)/2 < 1
  norm_num

abbrev nearHeight (t : ℝ) : Filter (ℕ × ℝ) := atTop ×ˢ 𝓝 t

def side (a : ℕ → ℝ) (p : ℕ × ℝ) : ℂ := samplePoint (a p.1) p.2

def IsSide (a : ℕ → ℝ) : Prop := ∀ X, |a X| = eta X

theorem right_side : IsSide eta := fun X => abs_of_pos (eta_pos X)

theorem left_side : IsSide (fun X => -eta X) :=
  fun X => (abs_neg _).trans (right_side X)

variable {a : ℕ → ℝ}

theorem IsSide.tendsto (ha : IsSide a) : Tendsto a atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact eta_tendsto.congr' (Eventually.of_forall fun X =>
    (ha X).symm.trans (Real.norm_eq_abs (a X)).symm)

theorem IsSide.sample (ha : IsSide a) (t : ℝ) :
    Tendsto (side a) (nearHeight t) (𝓝 (axisPoint t)) := by
  have hx : Tendsto (fun p : ℕ × ℝ => 1/2 + a p.1) (nearHeight t) (𝓝 ((1 : ℝ)/2)) := by
    simpa only [Function.comp_apply, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ)/2)).add
        (ha.tendsto.comp (show Tendsto Prod.fst (nearHeight t) atTop from tendsto_fst))
  have hy : Tendsto Prod.snd (nearHeight t) (𝓝 t) := tendsto_snd
  change Tendsto (fun p : ℕ × ℝ => Complex.mk (1/2 + a p.1) p.2)
    (nearHeight t) (𝓝 (Complex.mk (1/2) t))
  simp only [Complex.mk_eq_add_mul_I]
  exact hx.ofReal.add (hy.ofReal.mul_const Complex.I)

theorem IsSide.separation (ha : IsSide a) (t : ℝ) (p : ℕ × ℝ) :
    eta p.1 ≤ ‖side a p - axisPoint t‖ := by
  have h := Complex.abs_re_le_norm (side a p - axisPoint t)
  rw [Complex.sub_re] at h
  change |((1 : ℝ)/2 + a p.1) - 1/2| ≤ _ at h
  rwa [add_sub_cancel_left, ha p.1] at h

theorem IsSide.away (ha : IsSide a) (t : ℝ) (p : ℕ × ℝ) :
    side a p ≠ axisPoint t :=
  sub_ne_zero.mp (norm_pos_iff.mp ((eta_pos p.1).trans_le (ha.separation t p)))

theorem IsSide.punctured (ha : IsSide a) (t : ℝ) :
    Tendsto (side a) (nearHeight t) (𝓝[≠] axisPoint t) :=
  tendsto_nhdsWithin_iff.mpr ⟨ha.sample t, Eventually.of_forall (ha.away t)⟩

theorem geometric_scale (n : ℕ) (C : ℝ) {q : ℝ} (hq : 0 ≤ q) (hl : q < 1) :
    Tendsto (fun X => C * q ^ degree X / eta X ^ n) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_mul_const_pow_of_lt_one n hq hl).comp degree_atTop).const_mul
    (C * 4^n)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun X => ?_)
  change C * 4^n * ((degree X : ℝ)^n * q ^ degree X) = C * q ^ degree X / eta X ^ n
  rw [eta, one_div, inv_pow, div_inv_eq_mul, mul_pow]
  ring

namespace EulerMatch

variable {H : StripLFamily} {m : H.Object} (A : EulerMatch H m)

def jetError (X : ℕ) (z : ℂ) : ℝ :=
  ‖A.data.approx X z - A.U z‖ + ‖deriv (A.data.approx X) z - deriv A.U z‖

/-- Only the neighborhoods of axis points in (3) are used. -/
def GeometricJets : Prop :=
  ∀ t, ∃ C q : ℝ, 0 ≤ q ∧ q < 1 ∧
    ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 (axisPoint t),
      A.jetError p.1 p.2 ≤ C * q ^ degree p.1

/-- Polynomial loss at a multiple zero is harmless at a fixed height. -/
theorem scaled_error (hj : A.GeometricJets) (ha : IsSide a) (t : ℝ) (n : ℕ)
    (e : ℕ × ℝ → ℂ) (he : ∀ p, ‖e p‖ ≤ A.jetError p.1 (side a p)) :
    Tendsto (fun p => e p / ((side a p - axisPoint t)^n)^2)
      (nearHeight t) (𝓝 0) := by
  obtain ⟨C, q, hq, hl, hbound⟩ := hj t
  have hf : Tendsto Prod.fst (nearHeight t) atTop := tendsto_fst
  have hlim := (geometric_scale (n*2) C hq hl).comp hf
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [(hf.prodMk (ha.sample t)).eventually hbound] with p hp
  rw [norm_div, norm_pow, norm_pow]
  have hden : eta p.1 ^ (n*2) ≤ (‖side a p - axisPoint t‖ ^ n)^2 := by
    rw [← pow_mul]
    exact pow_le_pow_left₀ (eta_pos _).le (ha.separation t p) _
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos (eta_pos _) _) hden).trans
    (div_le_div_of_nonneg_right ((he p).trans hp) (pow_pos (eta_pos _) _).le)

end EulerMatch

end Secondgen.Admission.OddURH.WX05

end
