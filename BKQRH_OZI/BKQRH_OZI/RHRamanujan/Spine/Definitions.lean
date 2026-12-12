import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.OZIImplication
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section

namespace BKQ.RHRamanujan

/-- The literal Mathlib Riemann hypothesis. -/
abbrev RHZeta : Prop := _root_.RiemannHypothesis

/--
The two paper-closed BKQR identities consumed by this formal bridge.
They are explicit theorem inputs rather than new global axioms:

* the positive exceptional residue vanishes exactly when OZI holds;
* BKQRH splits into classical RH and OZI.
-/
structure CanonicalBKQRData where
  rho : ℝ
  rho_nonneg : 0 ≤ rho
  rho_lt_one_sixteenth : rho < (1 : ℝ) / 16
  ozi_iff_rho_zero : OZI ↔ rho = 0
  bkqrh_iff_rh_and_ozi : CX_BKQRH ↔ RHZeta ∧ OZI

/-- Minimal rank-one Satake data needed by the BKQR reduction. -/
structure RankOneSatakeDatum where
  q : ℝ
  q_gt_one : 1 < q
  alpha : ℝ
  alpha_ne_zero : alpha ≠ 0

/-- The single normalized BKQR coefficient `A₂ = 1 + 4ρ`. -/
def satakeParameter (D : CanonicalBKQRData) : ℝ :=
  1 + 4 * D.rho

theorem one_le_satakeParameter (D : CanonicalBKQRData) :
    1 ≤ satakeParameter D := by
  dsimp [satakeParameter]
  linarith [D.rho_nonneg]

theorem satakeParameter_pos (D : CanonicalBKQRData) :
    0 < satakeParameter D :=
  lt_of_lt_of_le zero_lt_one (one_le_satakeParameter D)

/-- The canonical one-place, rank-one BKQR Satake datum. -/
def bkqrSatakeDatum (D : CanonicalBKQRData) : RankOneSatakeDatum where
  q := 2
  q_gt_one := by norm_num
  alpha := satakeParameter D
  alpha_ne_zero := ne_of_gt (satakeParameter_pos D)

/-- Rank-one Ramanujan is the unit-modulus condition on the sole parameter. -/
def RankOneSatakeRamanujan (S : RankOneSatakeDatum) : Prop :=
  |S.alpha| = 1

/-- The canonical BKQR Ramanujan proposition. -/
abbrev RAM_BKQR (D : CanonicalBKQRData) : Prop :=
  RankOneSatakeRamanujan (bkqrSatakeDatum D)

end BKQ.RHRamanujan
