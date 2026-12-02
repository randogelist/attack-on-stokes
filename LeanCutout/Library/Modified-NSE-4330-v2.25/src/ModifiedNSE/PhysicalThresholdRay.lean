import ModifiedNSE.SmallDataAB

/-! Rescaling the explicit Galerkin witness through the full sufficient viscosity interval. -/

set_option autoImplicit false

namespace ModifiedNSE
noncomputable section

variable {d : ℕ}

theorem viscosityThreshold_scale (s : ℝ) (a : Physical.Field d) :
    ViscosityUnion.viscosityThreshold (Periodic.scaleField s a) =
      |s| * ViscosityUnion.viscosityThreshold a := by
  change Wiener.C d * AllOrderMoments.initialMoment d (Periodic.scaleField s a) =
    |s| * (Wiener.C d * AllOrderMoments.initialMoment d a)
  rw [AllOrderMoments.initialMoment_scale]
  ring

/-- A physical solution at the explicit viscosity 1+C M for each rescaled
datum yields a physical solution at every viscosity strictly above C M. -/
theorem regularAboveThreshold_of_explicit
    (atWitness : ∀ b : Physical.Field d, Periodic.Admissible b →
      Periodic.Regular (Monster.viscosity b) b)
    (a : Physical.Field d) (ha : Periodic.Admissible a) (ν : ℝ)
    (hν : ViscosityUnion.viscosityThreshold a < ν) :
    Periodic.Regular ν a := by
  let s := ν - ViscosityUnion.viscosityThreshold a
  have hs : 0 < s := sub_pos.mpr hν
  let b := Periodic.scaleField s⁻¹ a
  have hb : Periodic.Admissible b := Periodic.admissible_scale s⁻¹ ha
  have hscale : s * Monster.viscosity b = ν := by
    change s * (ViscosityUnion.viscosityThreshold (Periodic.scaleField s⁻¹ a) + 1) = ν
    rw [viscosityThreshold_scale, abs_of_pos (inv_pos.mpr hs), mul_add, ← mul_assoc,
      mul_inv_cancel₀ hs.ne', one_mul, mul_one]
    dsimp only [s]
    ring
  have h := Periodic.regular_scale s hs (atWitness b hb)
  rw [hscale] at h
  simpa only [b, Periodic.scaleField_inv_scale hs.ne'] using h

/-- The distinguished arbitrary-dimensional physical construction supplies
the B side on its unit-viscosity Fourier ball. -/
theorem unitSmallData_of_explicit
    (atWitness : ∀ b : Physical.Field d, Periodic.Admissible b →
      Periodic.Regular (Monster.viscosity b) b) :
    UnitSmallData d d (1 / Wiener.C d) := by
  intro a ha hsmall
  apply regularAboveThreshold_of_explicit atWitness a ha
  change Wiener.C d * AllOrderMoments.initialMoment d a < 1
  simpa only [mul_comm] using (lt_div_iff₀ (Wiener.C_pos d)).mp hsmall

end
end ModifiedNSE
