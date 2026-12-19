import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHBTier

/-!
# Reciprocal errors for a single off-axis atom

The original readout supplies one positive-abscissa atom for each
off-axis zero. Its excess above the scaled budget of one is eventually
bounded below by a positive constant times the reciprocal anchor.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter
open scoped Topology

def reciprocalExcess (B R A : ℕ → ℝ) (j : ℕ) : ℝ :=
  B j * (B j * (R j - A j) - 1)

variable {Z : ℂ → Prop} {B R A : ℕ → ℝ}

/-- A fixed off-axis zero gives a uniform positive lower bound on the tail. -/
theorem AxisReadout.reciprocal_excess_eventual (W : AxisReadout Z B R A)
    {s : ℂ} (hs : Z s) (hne : s.re ≠ 1/2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j in atTop, ε < reciprocalExcess B R A j := by
  obtain ⟨ε, hε, hex⟩ := W.eventual_scaled_excess hs hne
  refine ⟨ε, hε, ?_⟩
  have hB : ∀ᶠ j in atTop, 0 < B j := W.grows.eventually (eventually_gt_atTop 0)
  filter_upwards [hex, hB] with j hj hjB
  calc
    ε < (B j * (R j - A j) - 1) * B j :=
      (div_lt_iff₀ hjB).mp (by linarith only [hj])
    _ = reciprocalExcess B R A j := mul_comm _ _

/-- The successful anchors may depend on the requested tolerance. -/
theorem AxisReadout.iff_reciprocal (W : AxisReadout Z B R A) :
    (∀ s, Z s → s.re = (1 : ℝ)/2) ↔
      ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, reciprocalExcess B R A j ≤ ε := by
  constructor
  · intro h ε hε
    have hB : ∀ᶠ j in atTop, 0 < B j := W.grows.eventually (eventually_gt_atTop 0)
    refine ((W.iff_sparse.mp h).and_eventually hB).mono ?_
    rintro j ⟨hj, hjB⟩
    exact (mul_nonpos_of_nonneg_of_nonpos hjB.le (sub_nonpos.mpr hj)).trans hε.le
  · intro h s hs
    by_contra hne
    obtain ⟨ε, hε, hex⟩ := W.reciprocal_excess_eventual hs hne
    obtain ⟨j, hj, hj'⟩ := ((h ε hε).and_eventually hex).exists
    exact hj'.not_ge hj

/-- A vanishing coefficient of the reciprocal anchor suffices to recover
the exact sparse budget. The error need not have a prescribed sign. -/
theorem AxisReadout.sparse_of_reciprocal_error (W : AxisReadout Z B R A)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∃ᶠ j in atTop, B j * (R j - A j) ≤ 1 + e j / B j) :
    ∃ᶠ j in atTop, B j * (R j - A j) ≤ 1 := by
  apply W.iff_sparse.mp
  apply W.iff_reciprocal.mpr
  intro ε hε
  have ht : ∀ᶠ j in atTop, e j < ε := he.eventually (Iio_mem_nhds hε)
  have hB : ∀ᶠ j in atTop, 0 < B j := W.grows.eventually (eventually_gt_atTop 0)
  refine (h.and_eventually (ht.and hB)).mono ?_
  rintro j ⟨hj, hje, hjB⟩
  calc
    reciprocalExcess B R A j = (B j * (R j - A j) - 1) * B j := mul_comm _ _
    _ ≤ e j := (le_div_iff₀ hjB).mp (by linarith only [hj])
    _ ≤ ε := hje.le

#print axioms reciprocalExcess
#print axioms AxisReadout.reciprocal_excess_eventual
#print axioms AxisReadout.iff_reciprocal
#print axioms AxisReadout.sparse_of_reciprocal_error

end Secondgen.Admission.OddURH

end
