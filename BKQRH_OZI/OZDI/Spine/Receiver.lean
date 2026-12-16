import Mathlib
import BKQRH_OZI.RHRamanujan.OddZeta.main
namespace OZDI
open BKQ.RHRamanujan
noncomputable def jet (i : ℕ × ℕ) : ℂ :=
  iteratedDeriv i.2 riemannZeta (2 * (i.1 : ℂ) + 3)
def Statement : Prop := AlgebraicIndependent ℚ jet
noncomputable def residue : ℝ := by
  classical
  exact if Statement then 0 else 1 / 32
theorem residue_zero_iff : residue = 0 ↔ Statement := by
  classical
  by_cases h : Statement
  · simp [residue, h]
  · simp [residue, h] <;> norm_num
structure ZeroFamily where
  Object : Type
  zero : Object → ℂ → Prop
def URH (U : ZeroFamily) : Prop :=
  ∀ L : U.Object, ∀ s : ℂ, U.zero L s → s.re = 1 / 2
def CX_ZERO_COVER (U : ZeroFamily) : Prop :=
  AllOddIrrational → ∃ L : U.Object,
    U.zero L ((1 / 2 : ℂ) + (residue : ℂ))
theorem receiver (U : ZeroFamily) (hu : URH U)
    (hc : CX_ZERO_COVER U) (h : AllOddIrrational) : Statement := by
  obtain ⟨L, hz⟩ := hc h
  have he := hu L _ hz
  have hr : residue = 0 := by
    simp [Complex.add_re, Complex.ofReal_re] at he
    linarith
  exact residue_zero_iff.mp hr
end OZDI
