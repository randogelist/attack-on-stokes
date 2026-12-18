import PreLean.Spine.Admission.PArithmetic
import PreLean.Foundations.A9ResolventTraceJets

/-!
# Scalar resolvent jets for the shifted P-functional

Each atom has pole at the reciprocal of its GP coordinate. We evaluate
the derivatives of individual resolvents before summing the weighted jets.
-/

noncomputable section

namespace Secondgen.Admission

open Secondgen.Foundations

def gpResolvent (n : ℕ) (z : ℂ) : ℂ := (z - (point n : ℂ)⁻¹)⁻¹

theorem gpResolvent_isResolventFamily (n : ℕ) :
    A9.IsResolventFamily {(point n : ℂ)⁻¹}ᶜ (point n : ℂ)⁻¹ (gpResolvent n) := by
  refine ⟨isOpen_compl_singleton, ?_⟩
  intro z hz
  have h : z - (point n : ℂ)⁻¹ ≠ 0 := sub_ne_zero.mpr hz
  simp only [gpResolvent, smul_eq_mul, mul_one]
  exact ⟨inv_mul_cancel₀ h, mul_inv_cancel₀ h⟩

theorem gpResolvent_zero (n : ℕ) : gpResolvent n 0 = -(point n : ℂ) := by
  rw [gpResolvent, zero_sub, inv_neg, inv_inv]

/-- Multiplication by the negative pole normalizes the scalar resolvent at zero. -/
theorem gpResolvent_jet_normalized (n r : ℕ) :
    (-(point n : ℂ)⁻¹) * iteratedDeriv r (gpResolvent n) 0 =
      (Nat.factorial r : ℂ) * (point n : ℂ) ^ r := by
  have hp : (point n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold point; positivity)
  have hz : (0 : ℂ) ∈ ({(point n : ℂ)⁻¹} : Set ℂ)ᶜ := (inv_ne_zero hp).symm
  rw [A9.resolvent_jets (gpResolvent_isResolventFamily n) r 0 hz, gpResolvent_zero, smul_eq_mul,
    pow_succ (-(point n : ℂ))]
  calc
    _ = (Nat.factorial r : ℂ) * ((-1 : ℂ) ^ r * (-(point n : ℂ)) ^ r) *
        ((point n : ℂ)⁻¹ * (point n : ℂ)) := by ring
    _ = _ := by rw [← mul_pow, neg_mul_neg, one_mul, inv_mul_cancel₀ hp, mul_one]

/-- A9 gives the atomwise jets, whose series is the factorial multiple of the A4 moment. -/
theorem resolvent_jet_hasSum (I : Finset Index) (p : Poly) (r : ℕ) :
    HasSum (fun n => beta I p n * (-(point n : ℂ)⁻¹) * iteratedDeriv r (gpResolvent n) 0)
      ((Nat.factorial r : ℂ) * PFunctional I p (shiftedJet r)) := by
  refine ((shifted_moment_hasSum I p r).mul_left (Nat.factorial r : ℂ)).congr_fun ?_
  intro n
  rw [mul_assoc, gpResolvent_jet_normalized, mul_left_comm]

end Secondgen.Admission
