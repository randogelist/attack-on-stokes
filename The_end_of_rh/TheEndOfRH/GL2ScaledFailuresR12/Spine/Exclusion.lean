import TheEndOfRH.GL2ScaledFailuresR12.Spine.Absorption
import TheEndOfRH.GL2ScaledFailuresR12.Spine.Contour

/-! The version of (271) with a shrinking exponent saving. -/

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled.R12

open Filter
open scoped Classical

variable {M X : Type*} [Monoid X]

def relaxedSize (R : ℝ) : ℝ := Real.exp (R - R / Real.sqrt (Real.log R))

def Relaxed271 (D : Twists M X) (J : ℕ) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∃ l, D.atMod R l ∧
    ((crowded D J l R (R / Real.log R)).card : ℝ) ≤ relaxedSize R

theorem sqrt_log_above (b : ℝ) :
    ∀ᶠ R : ℝ in atTop, 1 < R ∧ b < Real.sqrt (Real.log R) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (b^2))] with R hr hb
  refine ⟨hr, ?_⟩
  by_contra hn
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg (Real.log R)) (le_of_not_gt hn) 2
  rw [Real.sq_sqrt (Real.log_pos hr).le] at hs
  exact hb.not_ge hs

theorem relaxedSize_lt (C : ℝ) :
    ∀ᶠ R : ℝ in atTop, relaxedSize R < lowerSize C R := by
  filter_upwards [sqrt_log_above C] with R hR
  have hr : 0 < R := by linarith only [hR.1]
  have hl := Real.log_pos hR.1
  have hs := Real.sqrt_pos.2 hl
  have hdiv : C * R / Real.log R < R / Real.sqrt (Real.log R) := by
    apply (div_lt_div_iff₀ hl hs).mpr
    calc
      C * R * Real.sqrt (Real.log R)
          < Real.sqrt (Real.log R) * R * Real.sqrt (Real.log R) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hR.2 hr) hs
      _ = R * (Real.sqrt (Real.log R))^2 := by ring
      _ = R * Real.log R := by rw [Real.sq_sqrt hl.le]
  exact Real.exp_lt_exp.mpr (sub_lt_sub_left hdiv R)

theorem relaxed_of_fixed {D : Twists M X} {J : ℕ} (ht : Test271 D J) :
    Relaxed271 D J := by
  obtain ⟨ε, he, hu⟩ := ht
  unfold Relaxed271
  filter_upwards [hu, sqrt_log_above (1 / ε)] with R hR hb
  obtain ⟨l, hl, hle⟩ := hR
  refine ⟨l, hl, hle.trans (Real.exp_le_exp.mpr ?_)⟩
  have hs := Real.sqrt_pos.2 (Real.log_pos hb.1)
  have he' := (div_lt_iff₀ he).mp hb.2
  have hd : R / Real.sqrt (Real.log R) ≤ ε * R := by
    apply (div_le_iff₀ hs).mpr
    have hr : 0 ≤ R := by linarith only [hb.1]
    linarith only [mul_le_mul_of_nonneg_right he'.le hr]
  linarith only [hd]

/-- At each modulus (269) forces more generators than the relaxed test
allows. Pull both estimates back to the same U before choosing a modulus. -/
theorem band_of_relaxed {D : Twists M X} {T : ℝ → ℝ} {J : ℕ}
    (hJ : 0 < J) (hn : Concentration269 D T J) (ht : Relaxed271 D J) :
    Band77 T := by
  obtain ⟨a, ha, hcenter⟩ := hn
  unfold Relaxed271 at ht
  apply band_of_no_threat
  intro c hc
  obtain ⟨C, _, hlower⟩ := hcenter c hc
  have hlim := fixedR_limit hJ
  have hthreshold : ∀ᶠ R : ℝ in atTop, R / Real.log R ≤ a * R := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 / a))] with R hr hl
    have hi := (div_le_iff₀ ha).mp hl
    apply (div_le_iff₀ (Real.log_pos hr)).mpr
    have hr' : 0 ≤ R := by linarith
    linarith only [mul_le_mul_of_nonneg_right hi hr']
  filter_upwards [hlower, hlim.eventually hthreshold,
    hlim.eventually (relaxedSize_lt C), hlim.eventually ht] with U hU hcut hgap hw
  intro hth
  obtain ⟨l, hl, hle⟩ := hw
  refine (not_le_of_gt hgap) ((hU hth l hl).trans (le_trans ?_ hle))
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hg, hf, hz⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hg, hf, fun j hj => hcut.trans (hz j hj)⟩

theorem concentration_of_estimates {D : Twists M X} {T : ℝ → ℝ} {J : ℕ}
    (hJ : 0 < J) (hm : MomentInput D T J) (hd : DiskInput D J) :
    Concentration269 D T J :=
  concentration_of_product hJ (product_of_moments (joint_of_input hJ hm))
    (contour_of_disk hJ hd)

theorem GL2_BAND77_OF_RELAXED_271 {D : Twists M X} {T : ℝ → ℝ} {J : ℕ}
    (hJ : 0 < J) (hm : MomentInput D T J) (hd : DiskInput D J)
    (ht : Relaxed271 D J) : Band77 T :=
  band_of_relaxed hJ (concentration_of_estimates hJ hm hd) ht

end R07GL2.Scaled.R12
end
