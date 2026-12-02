import Spine.Bridges.WR05C_L5_TRACE_Native
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
namespace AttackOnStokes.Bridges.FourierWeight
open MeasureTheory Set FourierTrace
open scoped ENNReal
noncomputable section

/-- Ratio of the normalized amplitudes, for either sign of the physical order. -/
private theorem ratio_bound {q : ℝ} (h1 : 1 ≤ q) (h2 : q ≤ (2*Real.pi)^2) (r : ℝ) :
    q^(r/2) ≤ (2*Real.pi)^|r| := by
  have hp : 0 ≤ 2*Real.pi := by positivity
  calc
    q^(r/2) ≤ q^(|r|/2) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith [le_abs_self r])
    _ ≤ ((2*Real.pi)^2)^(|r|/2) := Real.rpow_le_rpow (by linarith) h2 (by positivity)
    _ = _ := by
      rw [← Real.rpow_two,← Real.rpow_mul hp]; congr 1; ring

theorem pointwise {δ q : ℝ} (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hn : 0 < δ+q) (r : ℝ) :
    let a := δ+4*Real.pi^2*q
    let b := δ+q
    a^(r/2) ≤ (2*Real.pi)^|r| * b^(r/2) ∧ b^(r/2) ≤ (2*Real.pi)^|r| * a^(r/2) := by
  let a := δ+4*Real.pi^2*q
  let b := δ+q
  have hπ : 1 ≤ 4*Real.pi^2 := by nlinarith [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
  have lo : b ≤ a := by dsimp [a,b]; nlinarith [mul_nonneg (sub_nonneg.mpr hπ) hq]
  have hi : a ≤ (2*Real.pi)^2*b := by dsimp [a,b]; nlinarith [mul_nonneg (sub_nonneg.mpr hπ) hδ]
  have hb : 0 < b := hn
  have ha : 0 < a := hb.trans_le lo
  have B (s : ℝ) := ratio_bound ((one_le_div (show 0 < b from hn)).mpr lo) ((div_le_iff₀ hn).mpr hi) s
  change a^(r/2) ≤ _*b^(r/2) ∧ b^(r/2) ≤ _*a^(r/2)
  constructor
  · apply (div_le_iff₀ (Real.rpow_pos_of_pos hb _)).mp
    simpa only [Real.div_rpow ha.le hb.le] using B r
  · apply (div_le_iff₀ (Real.rpow_pos_of_pos ha _)).mp
    have h := B (-r)
    change (a/b)^(-r/2) ≤ (2*Real.pi)^|-r| at h
    rw [show -r/2= -(r/2) by ring,Real.rpow_neg (div_nonneg ha.le hb.le),Real.div_rpow ha.le hb.le,inv_div,abs_neg] at h
    exact h

variable {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V] [NormedSpace ℝ V]

def amplitude (m : α → ℝ) (r : ℝ) (g : α → V) (ξ : α) := m ξ^(r/2) • g ξ

/-- Two-sided comparison of the actual weighted L² norms, valid even
for negative order and with the registered physical multiplier constant. -/
theorem norm_comparison (μ : Measure α) (δ r : ℝ) (q : α → ℝ) (g : α → V) (hδ : 0 ≤ δ)
    (hq : ∀ ξ, 0 ≤ q ξ) (hp : ∀ ξ, 0 < δ+q ξ) :
    let a := amplitude (fun ξ => δ+4*Real.pi^2*q ξ) r g
    let b := amplitude (fun ξ => δ+q ξ) r g
    let c := ENNReal.ofReal ((2*Real.pi)^|r|)
    eLpNorm a 2 μ ≤ c*eLpNorm b 2 μ ∧ eLpNorm b 2 μ ≤ c*eLpNorm a 2 μ := by
  have pn (u : ℝ) (hu : 0 ≤ u) (ξ : α) : ‖u^(r/2) • g ξ‖ = u^(r/2)*‖g ξ‖ :=
    (norm_smul _ _).trans (by rw [Real.norm_of_nonneg (Real.rpow_nonneg hu _)])
  have bounds (ξ : α) := pointwise hδ (hq ξ) (hp ξ) r
  have hnon (ξ : α) : 0 ≤ δ+4*Real.pi^2*q ξ := add_nonneg hδ (mul_nonneg (by positivity) (hq ξ))
  constructor <;> apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2 <;> apply Filter.Eventually.of_forall <;> intro ξ
  all_goals
    simp only [amplitude,pn _ (hnon ξ) ξ,pn _ (hp ξ).le ξ,← mul_assoc]
  · exact mul_le_mul_of_nonneg_right (bounds ξ).1 (norm_nonneg (g ξ))
  · exact mul_le_mul_of_nonneg_right (bounds ξ).2 (norm_nonneg (g ξ))

#print axioms norm_comparison
end
end AttackOnStokes.Bridges.FourierWeight