import FRONTIER_WITNESS.Spine.Perturbation
import FRONTIER_WITNESS.Spine.Loewner
import FRONTIER_WITNESS.Spine.Geometry
import FRONTIER_WITNESS.Spine.JetDet
import FRONTIER_WITNESS.Spine.Sigma

/-! Numerical bounds from geometry alone. Only the finite arithmetic
instance will import the closed numeral proofs. -/
noncomputable section
namespace FrontierWitness
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

def centeredJet (X : ℝ) (r : Fin 16 → ℕ) := jetMatrix (offsets X r)

def JetBounds (C : Matrix (Fin 16) (Fin 16) ℝ) : Prop :=
  (1 : ℝ) / 2^479 < |C.det| ∧ SigmaBound C

def FineCells (X : ℝ) (r : Fin 16 → ℕ) : Prop :=
  InCells (1/16384) (fun j => coord X (r j))

theorem jet_entry_bound {s : Fin 16 → ℝ} (hl : ∀ i, 0 ≤ s i)
    (hu : ∀ i, s i ≤ Real.log 2) (i j : Fin 16) :
    |jetMatrix s i j| ≤ 1 := by
  have ht : s i ≤ 1 := (hu i).trans (by linarith only [Real.log_two_lt_d9])
  have he : Real.exp (-(2 * ((j.val / 4 : ℕ) : ℝ)) * s i) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (hl i))
  have hp : s i ^ (j.val % 4) ≤ 1 := pow_le_one₀ (hl i) ht
  have ha : 0 ≤ jetMatrix s i j :=
    mul_nonneg (pow_nonneg (hl i) (j.val % 4)) (Real.exp_pos _).le
  rw [abs_of_nonneg ha]
  exact (mul_le_mul hp he (Real.exp_pos _).le zero_le_one).trans (one_mul _).le

theorem centered_bounds {X : ℝ} {r : Fin 16 → ℕ} (hc : FineCells X r) :
    JetBounds (centeredJet X r) := by
  obtain ⟨hl, hh, hg⟩ := jet_spacing (X := X) (r := r) hc
  have hd := det_lower hl hh hg
  exact ⟨hd, sigma_of_det (centeredJet X r) (jet_entry_bound hl hh) hd⟩

/-- The arithmetic construction may be varied without changing either matrix estimate. -/
theorem FRONTIER_WITNESS_GRID {X : ℝ} {r : Fin 16 → ℕ} (hc : FineCells X r) :
    Loewner16 (frame X r) ∧ JetBounds (centeredJet X r) :=
  ⟨loewner_of_norm (frame X r) (gram_error_16 (t := fun j => coord X (r j)) hc),
    centered_bounds hc⟩

theorem centered_energy {X : ℝ} {r : Fin 16 → ℕ} (hc : FineCells X r)
    (v : Fin 16 → ℝ) :
    ((1 : ℝ) / 2^1052) * (∑ i, (v i)^2) ≤
      ∑ i, ((centeredJet X r *ᵥ v) i)^2 := by
  obtain ⟨hl, hh, hg⟩ := jet_spacing (X := X) (r := r) hc
  exact energy_of_det (centeredJet X r) (jet_entry_bound hl hh) (det_lower hl hh hg) v

theorem centered_injective {X : ℝ} {r : Fin 16 → ℕ} (hc : FineCells X r) :
    Function.Injective (centeredJet X r).mulVec :=
  injective_of_det (centeredJet X r) (centered_bounds hc).1

end FrontierWitness
end
