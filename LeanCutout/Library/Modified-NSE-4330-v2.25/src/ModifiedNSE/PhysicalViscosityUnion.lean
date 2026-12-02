import ModifiedNSE.PhysicalScaling
import ModifiedNSE.AllOrderMoments
import ModifiedNSE.PhysicalLowDimensions

/-! Positive viscosity rays for the unforced periodic physical equation. -/

set_option autoImplicit false

namespace ModifiedNSE
noncomputable section
open MeasureTheory
open scoped BigOperators

variable {d : ℕ}

private theorem coeff_scaleField (s : ℝ) (a : Physical.Field d) (k : Mode d) (i : Fin d) :
    Physical.coeff (Periodic.scaleField s a) k i = (s : ℂ) * Physical.coeff a k i := by
  unfold Physical.coeff UnitAddTorus.mFourierCoeff
  simp only [smul_eq_mul]
  have hpoint (x : Periodic.Torus d) :
      UnitAddTorus.mFourier (-k) x * ((Periodic.scaleField s a x i : ℝ) : ℂ) =
        (s : ℂ) * (UnitAddTorus.mFourier (-k) x * (a x i : ℂ)) := by
    change UnitAddTorus.mFourier (-k) x * ((s * a x i : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul]
    ring
  simp_rw [hpoint]
  exact integral_const_mul _ _

theorem AllOrderMoments.initialMoment_scale (m : ℕ) (s : ℝ) (a : Physical.Field d) :
    AllOrderMoments.initialMoment m (Periodic.scaleField s a) =
      |s| * AllOrderMoments.initialMoment m a := by
  unfold AllOrderMoments.initialMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑' k : Mode d, |s| * (LatticeMoments.wienerWeight m k * ‖Physical.coeff a k i‖) := by
      apply tsum_congr
      intro k
      rw [coeff_scaleField, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      ring
    _ = _ := tsum_mul_left

/-- The small-data input is imposed at unit viscosity only, on one Fourier ball. -/
def UnitSmallData (d m : ℕ) (ε : ℝ) : Prop :=
  ∀ a : Physical.Field d, Periodic.Admissible a →
    AllOrderMoments.initialMoment m a < ε → Periodic.Regular 1 a

/-- Each viscosity above the datum-dependent Fourier threshold works for
the full physical equation, assuming regularity on the unit-viscosity ball. -/
theorem regular_of_unit_small_data {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (small : UnitSmallData d m ε) (a : Physical.Field d) (ha : Periodic.Admissible a)
    (ν : ℝ) (hν : 0 < ν) (hlarge : AllOrderMoments.initialMoment m a / ε < ν) :
    Periodic.Regular ν a := by
  have hsize : AllOrderMoments.initialMoment m (Periodic.scaleField ν⁻¹ a) < ε := by
    rw [AllOrderMoments.initialMoment_scale, abs_of_pos (inv_pos.mpr hν), ← div_eq_inv_mul]
    exact (div_lt_iff₀ hν).mpr (by simpa only [mul_comm] using (div_lt_iff₀ hε).mp hlarge)
  exact (Periodic.regular_iff_unit_scale hν a).mpr
    (small _ (Periodic.admissible_scale ν⁻¹ ha) hsize)

/-- In every finite dimension a single unit-viscosity small-data theorem
suffices for the physical viscosity union. -/
theorem monster_theorem_regular_of_unit_small_data (d m : ℕ) {ε : ℝ}
    (hε : 0 < ε) (small : UnitSmallData d m ε) :
    (⋃ v : {ν : ℝ // 0 < ν}, {a : Physical.Field d | Periodic.Regular v.val a}) =
      ViscosityUnion.smoothData d := by
  ext a
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp h
    exact Monster.admissible_of_regular hv
  · intro ha
    let R := AllOrderMoments.initialMoment m a / ε
    have hR : 0 ≤ R := div_nonneg (AllOrderMoments.initialMoment_nonneg a m) hε.le
    have hν : 0 < R + 1 := by linarith
    exact Set.mem_iUnion.mpr ⟨⟨R + 1, hν⟩,
      regular_of_unit_small_data hε small a ha _ hν (lt_add_of_pos_right R zero_lt_one)⟩

end
end ModifiedNSE
