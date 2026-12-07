import GGH
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! E04.07 / B05. Direct variational route; no inverse or spectral API assumed.
B-Tier proof source. Native E-backed work check pending. -/

namespace AttackOnStokes
open scoped InnerProductSpace
noncomputable section

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem nonneg_le_of_sq_le_real {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  apply le_of_not_gt
  intro hlt
  have hp := mul_pos (sub_pos.mpr hlt) (show 0 < a + b by linarith)
  nlinarith only [h, hp]

/-- The residual coercive mass for the exact resolvent equation. -/
theorem normalEquation_mass (L : X →L[ℝ] Y) (r z : Y)
    (hz : L (L.adjoint z) + z = r) :
    ⟪r, L (L.adjoint z)⟫_ℝ =
      ‖L (L.adjoint z)‖ ^ 2 + ‖L.adjoint z‖ ^ 2 := by
  rw [← hz, inner_add_left, real_inner_self_eq_norm_sq]
  rw [← L.adjoint_inner_left (L.adjoint z) z, real_inner_self_eq_norm_sq]

/-- The singular-value bound follows directly from the adjoint equation. -/
theorem normalEquation_halfBound (L : X →L[ℝ] Y) (r z : Y)
    (hz : L (L.adjoint z) + z = r) :
    ‖L.adjoint z‖ ≤ ‖r‖ / 2 := by
  have hc : ⟪L (L.adjoint z), z⟫_ℝ = ‖L.adjoint z‖ ^ 2 := by
    rw [← L.adjoint_inner_right (L.adjoint z) z, real_inner_self_eq_norm_sq]
  have ha := norm_add_sq_real (L (L.adjoint z)) z
  rw [hz, hc] at ha
  have hs := norm_sub_sq_real (L (L.adjoint z)) z
  rw [hc] at hs
  have hsq : (2 * ‖L.adjoint z‖) ^ 2 ≤ ‖r‖ ^ 2 := by
    nlinarith only [ha, hs, sq_nonneg ‖L (L.adjoint z) - z‖]
  have h := nonneg_le_of_sq_le_real
    (mul_nonneg (Nat.cast_nonneg 2) (norm_nonneg (L.adjoint z))) (norm_nonneg _) hsq
  linarith

/-- Exact completion of the regularized square, without a closed-range assumption.
    In particular every actual finite correction is a lower certificate for
    the full tangent GP first moment. -/
theorem packetScore_completion (L : X →L[ℝ] Y) (r z : Y) (h : X)
    (hz : L (L.adjoint z) + z = r) :
    packetScore L r h + ‖h - L.adjoint z‖ ^ 2 +
      ‖L (h - L.adjoint z)‖ ^ 2 = ⟪r, L (L.adjoint z)⟫_ℝ := by
  let p := L.adjoint z
  let e := h - p
  change L p + z = r at hz
  change packetScore L r h + ‖e‖ ^ 2 + ‖L e‖ ^ 2 = ⟪r, L p⟫_ℝ
  have hh : h = p + e := by
    change h = p + (h - p)
    calc
      h = (h - p) + p := (sub_add_cancel h p).symm
      _ = p + (h - p) := add_comm _ _
  have hr : r - L h = z - L e := by
    rw [hh, map_add, ← hz]
    apply sub_eq_iff_eq_add.mpr
    calc
      L p + z = L p + ((z - L e) + L e) :=
        congrArg (fun t : Y => L p + t) (sub_add_cancel z (L e)).symm
      _ = (z - L e) + (L p + L e) := by ac_rfl
  have hc : ⟪z, L e⟫_ℝ = ⟪p, e⟫_ℝ := by
    exact (L.adjoint_inner_left e z).symm
  have hcp : ⟪L p, z⟫_ℝ = ‖p‖ ^ 2 := by
    change ⟪L (L.adjoint z), z⟫_ℝ = ‖L.adjoint z‖ ^ 2
    rw [← L.adjoint_inner_right (L.adjoint z) z, real_inner_self_eq_norm_sq]
  have hrr : ‖r‖ ^ 2 = ‖L p‖ ^ 2 + 2 * ‖p‖ ^ 2 + ‖z‖ ^ 2 := by
    rw [← hz, norm_add_sq_real, hcp]
  have hmass : ⟪r, L p⟫_ℝ = ‖L p‖ ^ 2 + ‖p‖ ^ 2 :=
    normalEquation_mass L r z hz
  unfold packetScore
  rw [hr, norm_sub_sq_real, hh, norm_add_sq_real, hc, hrr, hmass]
  ring

theorem packetScore_le_normalMass (L : X →L[ℝ] Y) (r z : Y) (h : X)
    (hz : L (L.adjoint z) + z = r) :
    packetScore L r h ≤ ⟪r, L (L.adjoint z)⟫_ℝ := by
  have he := packetScore_completion L r z h hz
  linarith only [he, sq_nonneg ‖h - L.adjoint z‖,
    sq_nonneg ‖L (h - L.adjoint z)‖]

theorem packetScore_optimum (L : X →L[ℝ] Y) (r z : Y)
    (hz : L (L.adjoint z) + z = r) :
    packetScore L r (L.adjoint z) = ⟪r, L (L.adjoint z)⟫_ℝ := by
  simpa using packetScore_completion L r z (L.adjoint z) hz

end
end AttackOnStokes
