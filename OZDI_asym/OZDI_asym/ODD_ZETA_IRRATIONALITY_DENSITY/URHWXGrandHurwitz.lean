import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandKernel
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd

/-!
# Growth for both entire Hurwitz terms

At the even kernel the constant at infinity depends on the residue.
Its dual always has constant 1. Both odd constants vanish.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

namespace Kernel

open HurwitzZeta

theorem even (a : UnitAddCircle) : Envelope (hurwitzEvenFEPair a).Λ₀ := by
  classical
  refine envelope _ rfl (by change (1/2 : ℝ) ≤ 2; norm_num) ?_ ?_
  · refine modified _ (fun x => evenKernel a x - (if a = 0 then 1 else 0)) ?_
      ((continuousOn_evenKernel a).sub continuousOn_const) (isBigO_atTop_evenKernel_sub a)
    intro x
    by_cases h : a = 0 <;> simp [hurwitzEvenFEPair, h]
  · refine modified _ (fun x => cosKernel a x - 1) ?_
      ((continuousOn_cosKernel a).sub continuousOn_const) (isBigO_atTop_cosKernel_sub a)
    intro x
    change (cosKernel a x : ℂ) - 1 = ((cosKernel a x - 1 : ℝ) : ℂ)
    simp

theorem odd (a : UnitAddCircle) : Envelope (hurwitzOddFEPair a).Λ₀ := by
  refine envelope _ rfl (by change (3/2 : ℝ) ≤ 2; norm_num) ?_ ?_
  · refine modified _ (oddKernel a) ?_ (continuousOn_oddKernel a) (isBigO_atTop_oddKernel a)
    exact fun x => sub_zero (oddKernel a x : ℂ)
  · refine modified _ (sinKernel a) ?_ (continuousOn_sinKernel a) (isBigO_atTop_sinKernel a)
    exact fun x => sub_zero (sinKernel a x : ℂ)

theorem half (s : ℂ) : ‖s / 2‖ ≤ ‖s‖ := by
  rw [norm_div, Complex.norm_ofNat]
  linarith only [norm_nonneg s]

private theorem divide {F : ℂ → ℂ} (h : Envelope F) : Envelope (fun s => F s / 2) := by
  simpa only [div_eq_mul_inv] using h.mul (Envelope.const (2 : ℂ)⁻¹)

theorem hurwitzEven (a : UnitAddCircle) : Envelope (completedHurwitzZetaEven₀ a) := by
  refine divide (F := fun s => (hurwitzEvenFEPair a).Λ₀ (s/2)) ?_
  exact (even a).comp (fun s => s/2) (fun s =>
    (half s).trans (le_add_of_nonneg_left zero_le_one))

theorem hurwitzOdd (a : UnitAddCircle) : Envelope (completedHurwitzZetaOdd a) := by
  have he : (hurwitzOddFEPair a).Λ = (hurwitzOddFEPair a).Λ₀ := by
    funext s
    simp only [WeakFEPair.Λ, (isStrong_hurwitzOddFEPair a).hf₀,
      (isStrong_hurwitzOddFEPair a).hg₀, smul_zero, sub_zero]
  refine divide (F := fun s => (hurwitzOddFEPair a).Λ ((s+1)/2)) ?_
  rw [he]
  refine (odd a).comp (fun s => (s+1)/2) (fun s => (half _).trans ?_)
  simpa only [norm_one, add_comm] using norm_add_le s (1 : ℂ)

end Kernel

end Secondgen.Admission.OddURH.GrandReadout

end
