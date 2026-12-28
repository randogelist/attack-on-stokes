import TheEndOfRH.GL2ScaledFailuresR12.Spine.Tail
import TheEndOfRH.GL2ScaledFailuresR12.Spine.Exclusion
import TheEndOfRH.GL2ScaledFailuresR12.Spine.Entry
import TheEndOfRH.GL2ScaledFailuresR12.Spine.Series
import TheEndOfRH.GL2ScaledFailuresR12.Spine.Finite
import TheEndOfRH.GL2ScaledFailuresR12.Spine.Majorant

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled.R12

open Filter
open scoped Classical

variable {M X : Type*} [Monoid X]

/-- Each disjunct pairs its own analytic estimates with its own open
arithmetic test. No intersection of the conductor sequences is assumed. -/
def Inputs (D : Twists M X) (T : ℝ → ℝ) : Prop :=
  (Tail261 D T ∧ Test264 D) ∨
  (∃ J : ℕ, 0 < J ∧ JointMoments D T J ∧ Contour270 D J ∧ Test271 D J) ∨
  (Entry284 D T ∧ Test286 D)

theorem GL2_CONCENTRATION_269 {D : Twists M X} {T : ℝ → ℝ} {J : ℕ}
    (hJ : 0 < J) (moments : JointMoments D T J) (contour : Contour270 D J) :
    Concentration269 D T J :=
  concentration_of_product hJ (product_of_moments moments) contour

theorem GL2_BAND77_OF_271 {D : Twists M X} {T : ℝ → ℝ} {J : ℕ}
    (hJ : 0 < J) (moments : JointMoments D T J) (contour : Contour270 D J)
    (test : Test271 D J) : Band77 T :=
  band_of_concentration hJ (GL2_CONCENTRATION_269 hJ moments contour) test

theorem GL2_BAND77_OF_INPUTS {D : Twists M X} {T : ℝ → ℝ}
    (h : Inputs D T) : Band77 T := by
  rcases h with ⟨hu, ht⟩ | ⟨J, hJ, hm, hc, ht⟩ | ⟨hu, ht⟩
  · exact band_of_few (few_of_tail hu) ht
  · exact GL2_BAND77_OF_271 hJ hm hc ht
  · exact band_of_grid hu ht

/-- Earlier estimates for the three routes. On the fixed-power route,
only the relaxed exclusion is requested. -/
def Estimates (D : Twists M X) (T : ℝ → ℝ) : Prop :=
  (Tail261 D T ∧ Test264 D) ∨
  (∃ J : ℕ, 0 < J ∧ MomentInput D T J ∧ DiskInput D J ∧ Relaxed271 D J) ∨
  (Raw284 D T ∧ Test286 D)

theorem GL2_BAND77_OF_ESTIMATES {D : Twists M X} {T : ℝ → ℝ}
    (h : Estimates D T) : Band77 T := by
  rcases h with ⟨hu, ht⟩ | ⟨J, hJ, hm, hd, ht⟩ | ⟨hu, ht⟩
  · exact band_of_few (few_of_tail hu) ht
  · exact GL2_BAND77_OF_RELAXED_271 hJ hm hd ht
  · exact band_of_grid (entry_of_raw hu) ht

/-- Independently of the zero data, a uniform bound on the trace
parameter eventually empties the band. -/
theorem band_eventually_empty {V : Type*} (through : ℕ → Finset V)
    (q : V → ℕ) (x : V → ℝ) (B : ℝ) (hb : ∀ n, ∀ v ∈ through n, x v ≤ B) :
    ∀ᶠ U : ℝ in atTop, bandMass through q x U = 0 := by
  have hp : (0 : ℝ) < 216663 / 1000000 := by norm_num
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (powerChart_limit hp).eventually (eventually_ge_atTop B)] with U hU hB
  have hcut : B ≤ U ^ (216663 / 1000000 : ℝ) := by
    rw [Real.rpow_def_of_pos hU, mul_comm (Real.log U)]
    exact hB
  unfold bandMass
  apply Finset.sum_eq_zero
  intro v hv
  obtain ⟨hm, _, _, hlow, _⟩ := Finset.mem_filter.mp hv
  exact False.elim (hlow.not_ge ((hb _ v hm).trans hcut))

theorem band_of_empty {T : ℝ → ℝ} (h : ∀ᶠ U : ℝ in atTop, T U = 0) : Band77 T := by
  unfold Band77
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  filter_upwards [h] with U hU
  rw [hU, norm_zero]
  exact mul_nonneg hc.le (norm_nonneg _)

end R07GL2.Scaled.R12
end
