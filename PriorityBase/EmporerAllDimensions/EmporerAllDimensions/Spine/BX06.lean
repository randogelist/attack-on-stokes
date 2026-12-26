import EmporerAllDimensions.Spine.BX05
import Spine.Bridges.EuclideanSobolev
import Mathlib.Algebra.BigOperators.Fin

/-! Dimension inclusions and the native Euclidean data space. The zero
coordinates are placed first. Coordinate permutations can move them next
to the other periodic coordinates. -/
set_option autoImplicit false
namespace EmporerAllDimensions.BX06
noncomputable section

open scoped BigOperators
open MeasureTheory
variable {d : ℕ}

def pad {α : Type*} [Zero α] (t : ℕ) (v : Fin d → α) : Fin (t + d) → α :=
  Fin.append (fun _ : Fin t => (0 : α)) v

def dropNew {α : Type*} (t : ℕ) (v : Fin (t + d) → α) : Fin d → α :=
  fun i => v (Fin.natAdd t i)

theorem dropNew_pad {α : Type*} [Zero α] (t : ℕ) (v : Fin d → α) :
    dropNew (d := d) t (pad t v) = v := by
  funext i
  simp only [dropNew, pad, Fin.append_right]

theorem pad_injective {α : Type*} [Zero α] (t : ℕ) :
    Function.Injective (pad (d := d) (α := α) t) := by
  intro u v h
  have he := congrArg (dropNew (d := d) (α := α) t) h
  simpa only [dropNew_pad] using he

theorem weight_pad (t : ℕ) (k : Lattice d) : weightSq (pad t k) = weightSq k := by
  unfold weightSq
  rw [Fin.sum_univ_add]
  simp [pad, Fin.append_left, Fin.append_right]

theorem dot_pad (t : ℕ) (ξ : Fin d → ℝ) (v : Fin d → ℂ) :
    BX05.dot (pad t ξ) (pad t v) = BX05.dot ξ v := by
  unfold BX05.dot
  rw [Fin.sum_univ_add]
  simp [pad, Fin.append_left, Fin.append_right]

theorem rad_pad (t : ℕ) (ξ : Fin d → ℝ) :
    BX05.rad (pad t ξ) = BX05.rad ξ := by
  unfold BX05.rad
  rw [Fin.sum_univ_add]
  simp [pad, Fin.append_left, Fin.append_right]

theorem project_pad (t : ℕ) (ξ : Fin d → ℝ) (v : Fin d → ℂ) :
    BX05.project (pad t ξ) (pad t v) = pad t (BX05.project ξ v) := by
  funext j
  unfold BX05.project BX05.longitudinal
  rw [dot_pad, rad_pad]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [pad, Fin.append_left]
  · simp [pad, Fin.append_right]

theorem pad_energy (t m : ℕ) (k : Lattice d) (v : Fin d → ℂ) :
    weightSq (pad t k) ^ m * (∑ i, ‖pad t v i‖ ^ 2) =
    weightSq k ^ m * (∑ i, ‖v i‖ ^ 2) := by
  rw [weight_pad, Fin.sum_univ_add]
  simp [pad, Fin.append_left, Fin.append_right]

open AttackOnStokes.Bridges.EuclideanSobolev

abbrev Data (d : ℕ) := {u : Physical d // Solenoidal u}
abbrev Frequencies (d : ℕ) := {b : Spectrum d //
  AttackOnStokes.Bridges.EuclideanSobolev.Admissible b}

/-- Restrict the native Sobolev transform to the exact real transverse subspaces.
There is no vanishing condition on the central Euclidean cell. -/
def euclidean (d : ℕ) : Data d ≃ₜ Frequencies d where
  toFun u := ⟨transform u.val, (admissible_iff u.val).mp u.property⟩
  invFun b := ⟨inverse b.val, (admissible_iff (inverse b.val)).mpr (by
    rw [transform_inverse]
    exact b.property)⟩
  left_inv u := Subtype.ext (inverse_transform u.val)
  right_inv b := Subtype.ext (transform_inverse b.val)
  continuous_toFun := (transform_continuous.comp continuous_subtype_val).subtype_mk
    (fun u => (admissible_iff u.val).mp u.property)
  continuous_invFun := (inverse_continuous.comp continuous_subtype_val).subtype_mk
    (fun b => (admissible_iff (inverse b.val)).mpr (by
      rw [transform_inverse]
      exact b.property))

theorem euclidean_schwartz (u : Data d) :
    SchwartzSpectrum u.val.val ↔ SchwartzSpectrum ((euclidean d) u).val.val :=
  fourier_schwartz_iff u.val.val

/-- The factor on the angular side cancels exactly, in each dimension and order. -/
theorem angular_energy (m : ℕ) (u : Data d) :
    physicalEnergy m u.val =
      ((2 * Real.pi) ^ d)⁻¹ * ∫ z : Space d,
        weight ((2 * Real.pi)⁻¹ • z) ^ m *
          coeffEnergy ((euclidean d) u).val ((2 * Real.pi)⁻¹ • z) := by
  exact (energy_identity m u.val).trans
    (angular_integral (fun ξ => weight ξ ^ m * coeffEnergy (transform u.val) ξ)).symm

end
end EmporerAllDimensions.BX06
