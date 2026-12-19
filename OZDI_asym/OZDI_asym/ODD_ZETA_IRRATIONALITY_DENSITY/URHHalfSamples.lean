import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRigidity
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHMajorant
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AnchorRows

/-!
# Uniqueness of centered odd samples from the half-scale rows

Subtracting two solutions cancels the prescribed row sums. The bound
on the binomial differences of the direct samples passes to this
difference, so the half-scale kernel theorem applies.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Anchored OZDIAsym.OddDensity

def HalfRow (y : ℕ → ℝ) (m : ℕ) : Prop :=
  HasSum (fun j : ℕ => ((2*j+2).choose (2*m+1) : ℝ) *
    (1/2 : ℝ)^(2*j+2) * y j) (1 / (3 : ℝ)^(2*m+2))

def HalfRows (y : ℕ → ℝ) : Prop := ∀ m, HalfRow y m

def DirectBound (y : ℕ → ℝ) : Prop :=
  ∃ B : ℝ, ∀ k : ℕ, ‖delta (fun j => ((1 + y j : ℝ) : ℂ)) k‖ ≤ B

theorem centered_half_rows : HalfRows centered := dyadic_centered

theorem centered_bounded : ∃ C : ℝ, ∀ j, |centered j| ≤ C := by
  refine ⟨centered 0, ?_⟩
  intro j
  have hp : 0 ≤ centered j := by
    rw [← (centered_sites j).tsum_eq]
    exact tsum_nonneg fun _ => by positivity
  rw [abs_of_nonneg hp]
  refine hasSum_le (fun i => ?_) (centered_sites j) (centered_sites 0)
  exact one_div_pow_le_one_div_pow_of_le
    (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by omega)

theorem centered_direct_eq : (fun j => ((1 + centered j : ℝ) : ℂ)) =
      (fun j : ℕ => riemannZeta (3 + 2 * (j : ℂ))) := by
    funext j
    have hj : ((2 * j + 3 : ℕ) : ℂ) = 3 + 2 * (j : ℂ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, add_comm]
    rw [Complex.ofReal_add, Complex.ofReal_one, centered_eq, hj]
    ring

theorem centered_direct_bound : DirectBound centered := by
  refine ⟨major 0, ?_⟩
  intro k
  rw [centered_direct_eq]
  exact major_antitone (Nat.zero_le k)

theorem half_difference {y z : ℕ → ℝ} {m : ℕ} (hy : HalfRow y m) (hz : HalfRow z m) :
    HasSum (fun j : ℕ => ((2*j+2).choose (2*m+1) : ℂ) *
      (1/2 : ℂ)^(2*j+2) * ((y j - z j : ℝ) : ℂ)) 0 := by
  have hs : HasSum (fun j : ℕ => ((2*j+2).choose (2*m+1) : ℝ) *
      (1/2 : ℝ)^(2*j+2) * (y j - z j)) 0 := by
    simpa only [mul_sub, sub_self] using hy.sub hz
  have hc := Complex.hasSum_ofReal.mpr hs
  push_cast at hc ⊢
  exact hc

private theorem direct_difference (y z : ℕ → ℝ) (k : ℕ) :
    delta (fun j => ((y j - z j : ℝ) : ℂ)) k =
      delta (fun j => ((1 + y j : ℝ) : ℂ)) k -
      delta (fun j => ((1 + z j : ℝ) : ℂ)) k := by
  have he : (fun j => ((y j - z j : ℝ) : ℂ)) =
      (fun j => ((1 + y j : ℝ) : ℂ) - ((1 + z j : ℝ) : ℂ)) := by
    funext j
    rw [← Complex.ofReal_sub, add_sub_add_left_eq_sub]
  rw [he]
  simp only [delta, mul_sub, Finset.sum_sub_distrib]

theorem half_samples_unique {y : ℕ → ℝ}
    (hb : ∃ C : ℝ, ∀ j, |y j| ≤ C) (hr : HalfRows y) (hd : DirectBound y) :
    y = centered := by
  obtain ⟨A, hy⟩ := hb
  obtain ⟨B, hc⟩ := centered_bounded
  obtain ⟨C, hdy⟩ := hd
  obtain ⟨D, hdc⟩ := centered_direct_bound
  let d : ℕ → ℂ := fun j => ((y j - centered j : ℝ) : ℂ)
  have h₁ : ∀ j, ‖d j‖ ≤ A + B := by
    intro j
    dsimp only [d]
    rw [Complex.ofReal_sub]
    refine (norm_sub_le _ _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact add_le_add (hy j) (hc j)
  have h₂ : ∀ k, ‖delta d k‖ ≤ C + D := by
    intro k
    dsimp only [d]
    rw [direct_difference]
    exact (norm_sub_le _ _).trans (add_le_add (hdy k) (hdc k))
  have hzero : d = 0 :=
    half_kernel_zero h₁ h₂ (fun m => half_difference (hr m) (centered_half_rows m))
  funext j
  have hj : ((y j - centered j : ℝ) : ℂ) = 0 := congrFun hzero j
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hj)

#print axioms centered_half_rows
#print axioms centered_bounded
#print axioms centered_direct_bound
#print axioms half_samples_unique

end Secondgen.Admission.OddURH

end
