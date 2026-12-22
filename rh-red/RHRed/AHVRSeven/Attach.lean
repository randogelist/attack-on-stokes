import RHRed.AHVRSeven.main
import RHRed.AHVRQuick.Spine.Selection
import RHRed.FitBudget

/-!
Optional attachment to the A08–A10 sources. The lift calculation adapts
RHRed/FitBudget.lean and compact New/Endgame/LongForms.lean by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. See NOTICE and LICENSE (Apache 2.0).
Use the new family for both the rows and all lift factors.
-/

set_option autoImplicit false

namespace RHRed.Twist

open Real Data Finset

set_option maxHeartbeats 0 in
theorem supplyFromSeven : Supply 2 := by
  intro P D
  obtain ⟨y, i, big, ⟨δ, index, I⟩, short⟩ := D.exists_family_covolumeSq_le.choose_spec
  obtain ⟨θ, o⟩ := RHRed.AHVRSeven.A01 D
  have A := Data.heightLe_volume_rows i big I short o
  choose c const nz vol using D.volume_iota_eq_prod_liftVolume
  have lifts : HeightLe (D.rowDim * (D.logB * D.budget - D.mainHeight))
      (∏ j ∈ Icc 1 D.m, fun ι ↦ D.liftVolume 1 j / D.liftVolume (θ ι) j) := (HeightLe.prod
    fun j h ↦ by exact heightLe_liftVolume_ratio o ⟨j, mem_Icc.1 h⟩).mono
    (by simp [mainHeight]; field_simp [(HasLogBound.pos D).ne']; rfl) fun _ ↦ le_rfl
  have consts : HeightLe (2 * (D.logB * D.budget)) fun ι ↦ (‖c (θ ι) / c 1‖ ^ 2 :)⁻¹ :=
    (const θ o).mono (by simpa using D.le_of_hasLogBound) fun _ ↦ le_rfl
  refine fromLifts D θ (fun _ => θ) (fun _ => div_ne_zero (nz _) (nz _))
    A lifts (consts.pow D.rowDim) ?_ ?_ ?_
  · exact fun ι ↦ (congrArg (‖ι.2 ·‖) (by simp [vol, mul_pow, div_pow, ← pow_mul]; ring)).le
  · unfold selected width cost
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left index (by norm_num))) le_rfl
  · have hb : D.b ≤ D.logB * D.budget := D.le_of_hasLogBound
    have hc : 4 * (D.logB * D.budget) + 4 * D.x ^ 99 +
        10 * log (1 + D.b ^ 2) * D.budget ≤ D.logB ^ 2 * D.budget := D.le_of_hasLogBound
    have hh : 2 * (D.logB * D.budget) ≤ cap D 2 - D.b := by
      unfold cap
      linarith only [hb, hc]
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) D.rowDim)]

end RHRed.Twist

namespace RHRed.AHVRSeven

open Finset Filter

variable {P : Parameters}

theorem attached_A08 (D : Data P) : D.m * D.remainder ≤ D.logB ^ 2 * D.budget :=
  RHRed.Twist.star D (RHRed.Twist.supplyFromSeven D)

theorem attached_A09 (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) :=
  RHRed.AHVRQuick.eventual_of_selected P
    (fun D _ ↦ (RHRed.AHVRQuick.star_iff_cut D).mp (attached_A08 D)) h

/-- The orbit identity is the independent arithmetic input in the selection step. -/
theorem attached_A10 (D : Data P) :
    D.remainder = D.a * (#D.thick *
      (primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁) +
        #D.tops * primeError P.d 1 D.x₁) :=
  RHRed.AHVRQuick.orbit_remainder D

#print axioms RHRed.Twist.supplyFromSeven
#print axioms RHRed.AHVRSeven.attached_A08
#print axioms RHRed.AHVRSeven.attached_A09
#print axioms RHRed.AHVRSeven.attached_A10

end RHRed.AHVRSeven
