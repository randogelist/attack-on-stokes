-- FREEZE AHVRPNT_DIFFERENTIAL · CONJECTURE_TEST · main
-- Preserve E01–E06 and both directions of E06. Proofs may change.
-- No RH, ScalarPNT or CX_PRELEAN hypothesis. Cancellation remains open.
-- The open assertion is a proposition and never a global hypothesis.

import PreLean.Spine.Admission.AHVRDifferential.Spine.Extraction
import Mathlib.Topology.Order.LiminfLimsup

set_option autoImplicit false
noncomputable section
namespace Secondgen.Admission

open Filter AHVRDifferential
open scoped Topology

-- E01. Least k, then greatest m at that k.
example (I : Finset Index) (a : Index) :
    IsLead I a ↔
      a ∈ I ∧ ∀ i ∈ I, a.1 < i.1 ∨ (a.1 = i.1 ∧ i.2 ≤ a.2) :=
  Iff.rfl

-- E02. Principal moments, sign and normalization.
example (j s : ℕ) :
    moment j s =
      AHVR.PrimeReconstruction.primePowerMoment
        (1 : DirichletCharacter ℂ 1) j (s : ℂ) := rfl

example (P : Poly) (a : Index) (N : ℕ) :
    ratio P a N =
      (∑ i ∈ P.vars, (gradient P i * (-1 : ℂ) ^ (a.2 + i.2)) *
        moment (N + i.2) (2 * i.1 + 3)) /
      moment (N + a.2) (2 * a.1 + 3) := rfl

example (a : Index) (N : ℕ) : denominator a N ≠ 0 :=
  denominator_ne_zero a N

-- E03. Extraction holds for every polynomial with a leading index.
example (P : Poly) (a : Index) (ha : IsLead P.vars a) :
    Tendsto (ratio P a) atTop (𝓝 (gradient P a)) :=
  moment_ratio_limit P a ha

-- E04. The open cancellation predicate.
def CX_AHVRPNT_DIFFERENTIAL : Prop :=
  ∀ (P : Poly) (a : Index), IsLead P.vars a → Relation P →
    liminf (fun N => ‖ratio P a N‖) atTop = 0

namespace AHVRDifferential

-- E05. Cancellation is equivalent to vanishing of the leading partial.
theorem ratio_liminf (P : Poly) (a : Index) (ha : IsLead P.vars a) :
    liminf (fun N => ‖ratio P a N‖) atTop = ‖gradient P a‖ :=
  (moment_ratio_limit P a ha).norm.liminf_eq

theorem differential_iff_leading :
    CX_AHVRPNT_DIFFERENTIAL ↔
      ∀ (P : Poly) (a : Index), IsLead P.vars a → Relation P → gradient P a = 0 := by
  constructor
  · intro h P a ha hp
    have hz := h P a ha hp
    rw [ratio_liminf P a ha, norm_eq_zero] at hz
    exact hz
  · intro h P a ha hp
    rw [ratio_liminf P a ha, h P a ha hp, norm_zero]

/-- If independence fails, a relation of least degree has a strictly positive
normalized liminf. The leading index is selected from its actual support. -/
theorem positive_liminf_of_dependence (h : ¬ AlgebraicIndependent ℚ zetaJet) :
    ∃ (P : Poly) (a : Index), P ≠ 0 ∧ evalP P = 0 ∧
      (∀ Q : Poly, Relation Q → Q ≠ 0 → P.totalDegree ≤ Q.totalDegree) ∧
      IsLead P.vars a ∧ 0 < liminf (fun N => ‖ratio P a N‖) atTop := by
  obtain ⟨P, hp, hn, hmin, hvars, hgrad⟩ := AHVRInputs.AX09 h
  obtain ⟨a, ha⟩ := exists_lead P.vars hvars
  refine ⟨P, a, hn, (AHVRInputs.AX07 P).mp hp, hmin, ha, ?_⟩
  rw [ratio_liminf P a ha]
  exact norm_pos_iff.mpr (hgrad a ha.1)

end AHVRDifferential

-- E06. Both directions, with no external hypothesis.
theorem algebraicIndependent_iff_ahvr_differential :
    AlgebraicIndependent ℚ zetaJet ↔
      CX_AHVRPNT_DIFFERENTIAL := by
  constructor
  · intro h
    apply differential_iff_leading.mpr
    intro P a _ hp
    rw [AHVRInputs.AX08 h hp]
    simp [gradient]
  · intro h
    by_contra hn
    obtain ⟨P, a, _, heval, _, ha, hpos⟩ := positive_liminf_of_dependence hn
    exact hpos.ne' (h P a ha ((AHVRInputs.AX07 P).mpr heval))

end Secondgen.Admission
end
