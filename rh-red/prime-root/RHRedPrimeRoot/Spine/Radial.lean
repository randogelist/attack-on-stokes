import RHRedPrimeRoot.Spine.Data
import RHCriterion
import RHNative.CompactPrimeError
import RHRed.LogThree
import RHRed.RadialOrbit

/-!
Adapted from RHRed/RadialOrbitDirect.lean. The scale argument derives from
RHNative/CompactPrimeError.lean and New/Main.lean of the compact GRH proof
by Levent Alpöge with Claude, copyright 2026 Anthropic, PBC. Apache 2.0.
The new data constructor is used at the first filter step. The star
inequality, coarse window, radial identity and final receiver are unchanged.
-/

namespace RHRedPrimeRoot
open DirichletCharacter Real Finset Filter Data Parameters ZMod Module

set_option maxHeartbeats 0 in
theorem radial_eventual (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
  filter_upwards [h.elim (RHRedPrimeRoot.data_of_uniform P), tendsto_log_atTop.const_mul_atTop (r := 1e6)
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
  calc
    primeError P.d P.N₀ D.x =
        D'.m * D'.remainder / D'.m / D'.a / #D.thick +
        (primeError P.d P.N₀ D'.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D'.x₁) := by
      simp [RHRed.RadialOrbit.remainder_eq, tops, card_placeClass_eq, field,
        HasLogBound.pos D', ne_of_gt]
    _ ≤ D'.logB ^ 2 * D'.budget / D'.m / D'.a / #D.thick + exp (-(1e6 * D.logX)) := by
      grw [RHNative.CompactPrimeError.star_inequality, w]
    _ ≤ _ := D'.le_of_hasLogBound (by grind)

theorem fixedBound : RHInterchange.FixedPrimeBound := by
  intro d hd ε hε
  let P : Parameters :=
    ⟨18480, d.1, dvd_refl _, d.2, RHInterchange.auxPrimeCongruences d hd⟩
  exact radial_eventual P hε

end RHRedPrimeRoot
