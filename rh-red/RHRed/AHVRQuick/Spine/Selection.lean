import RHRed.AHVRQuick.Spine.Orbit
import RHRed.LogThree
import New.Data.DataExist

/-!
The scale choice adapts RHRed.RadialOrbitDirect and the compact New/Main.lean
by Levent Alpöge with Claude, copyright 2026 Anthropic, PBC. See the compact
project's NOTICE and LICENSE (Apache 2.0). Only request a cut after selecting
the favorable window.
-/

namespace RHRed.AHVRQuick

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module

def SelectedCut (P : Parameters) : Prop :=
  ∀ D : Data P, primeError P.d P.N₀ D.x₁ -
    (towerDeg D.s : ℝ) / #D.thick * primeError P.d 1 D.x₁ ≤ exp (-(1e6 * D.logX)) → Cut D

set_option maxHeartbeats 0 in
/-- A09 needs the reduced scalar inequality only at favorable second scales. -/
theorem eventual_of_selected (P : Parameters) (supply : SelectedCut P)
    {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
  filter_upwards [h.elim (exists_data P), tendsto_log_atTop.const_mul_atTop (r := 1e6)
    (by bound) (RHRed.coarseWindow (isPolar_primeError PrimeSevenModEight.mod_eight
      (P.coprime_N₁_d 0).coprime_mul_right)
      (isPolar_primeError PrimeSevenModEight.mod_eight P.d.coprime_one_left))]
    with x ⟨D, _, _, l, e, H'⟩ W
  subst x
  simp only [log_exp, Set.mem_preimage, ← exp_mul] at *
  obtain := D.hasLogLower_of_le H', D.scale
  obtain ⟨u, ⟨a, b⟩, w⟩ := W (towerDeg D.s / #D.thick) ⟨by bound, D.le_of_hasLogBound⟩
  let D' := {D with logX₁ := u, scale := by grw [b, l] <;> grind}
  have := D'.hasLogLower_of_le H'
  have star := (star_iff_cut D').mpr (supply D' w)
  calc
    primeError P.d P.N₀ D.x =
        D'.m * D'.remainder / D'.m / D'.a / #D.thick +
        (primeError P.d P.N₀ D'.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D'.x₁) := by
      simp [orbit_remainder, tops, card_placeClass_eq, field,
        HasLogBound.pos D', ne_of_gt]
    _ ≤ D'.logB ^ 2 * D'.budget / D'.m / D'.a / #D.thick + exp (-(1e6 * D.logX)) := by
      grw [star, w]
    _ ≤ _ := D'.le_of_hasLogBound (by grind)

end RHRed.AHVRQuick
