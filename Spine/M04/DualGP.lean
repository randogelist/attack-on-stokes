import GGH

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
  have hap : 0 < a := lt_of_le_of_lt hb hlt
  have hs : b * b < a * a :=
    (mul_le_mul_of_nonneg_left hlt.le hb).trans_lt
      (mul_lt_mul_of_pos_right hlt hap)
  exact (not_lt_of_ge h) (by simpa only [pow_two] using hs)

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
  have hsum : 2 * ‖L.adjoint z‖ ^ 2 ≤ ‖L (L.adjoint z)‖ ^ 2 + ‖z‖ ^ 2 := by
    have hn := sq_nonneg ‖L (L.adjoint z) - z‖
    rw [hs] at hn
    apply sub_nonneg.mp
    calc
      0 ≤ ‖L (L.adjoint z)‖ ^ 2 - 2 * ‖L.adjoint z‖ ^ 2 + ‖z‖ ^ 2 := hn
      _ = (‖L (L.adjoint z)‖ ^ 2 + ‖z‖ ^ 2) - 2 * ‖L.adjoint z‖ ^ 2 := by
        simp only [sub_eq_add_neg]
        ac_rfl
  have hsq : (2 * ‖L.adjoint z‖) ^ 2 ≤ ‖r‖ ^ 2 := by
    calc
      (2 * ‖L.adjoint z‖) ^ 2 = (2 : ℝ) ^ 2 * ‖L.adjoint z‖ ^ 2 := mul_pow _ _ _
      _ = (2 + 2) * ‖L.adjoint z‖ ^ 2 := by rw [pow_two (2 : ℝ), two_mul (2 : ℝ)]
      _ = 2 * ‖L.adjoint z‖ ^ 2 + 2 * ‖L.adjoint z‖ ^ 2 := add_mul _ _ _
      _ ≤ (‖L (L.adjoint z)‖ ^ 2 + ‖z‖ ^ 2) + 2 * ‖L.adjoint z‖ ^ 2 :=
        add_le_add_right hsum _
      _ = ‖r‖ ^ 2 := by rw [ha]; ac_rfl
  have h := nonneg_le_of_sq_le_real
    (mul_nonneg (Nat.cast_nonneg 2) (norm_nonneg (L.adjoint z))) (norm_nonneg _) hsq
  have htwo : (0 : ℝ) < 2 := Nat.cast_pos.mpr (by decide : 0 < (2 : Nat))
  apply (le_div_iff₀ htwo).2
  calc
    ‖L.adjoint z‖ * 2 = 2 * ‖L.adjoint z‖ := mul_comm _ _
    _ ≤ ‖r‖ := h

/-- The additive cancellation used in the normal-equation square completion. -/
private theorem completion_scalar (a p z e f c : ℝ) :
    a + 2 * p + z - (z - 2 * c + f) - (p + 2 * c + e) + e + f = a + p := by
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg, two_mul]
  calc
    _ = (a + p) + ((p + -p) + (z + -z) + (c + -c) + (c + -c) +
        (e + -e) + (f + -f)) := by ac_rfl
    _ = a + p := by simp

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
  exact completion_scalar _ _ _ _ _ _

theorem packetScore_le_normalMass (L : X →L[ℝ] Y) (r z : Y) (h : X)
    (hz : L (L.adjoint z) + z = r) :
    packetScore L r h ≤ ⟪r, L (L.adjoint z)⟫_ℝ := by
  have he := packetScore_completion L r z h hz
  calc
    packetScore L r h = packetScore L r h + 0 := (add_zero _).symm
    _ ≤ packetScore L r h + (‖h - L.adjoint z‖ ^ 2 + ‖L (h - L.adjoint z)‖ ^ 2) :=
      add_le_add_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) _
    _ = packetScore L r h + ‖h - L.adjoint z‖ ^ 2 + ‖L (h - L.adjoint z)‖ ^ 2 :=
      (add_assoc _ _ _).symm
    _ = ⟪r, L (L.adjoint z)⟫_ℝ := he

theorem packetScore_optimum (L : X →L[ℝ] Y) (r z : Y)
    (hz : L (L.adjoint z) + z = r) :
    packetScore L r (L.adjoint z) = ⟪r, L (L.adjoint z)⟫_ℝ := by
  simpa using packetScore_completion L r z (L.adjoint z) hz

end
end AttackOnStokes
