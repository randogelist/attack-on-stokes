import BKQRH_OZDI.Spine.FourierCertificate
import Mathlib

noncomputable section
namespace SOLOBOLORH
open BKQRH_OZDI.FourierCertificate

def gradient (P : Probe) (i : ℕ × ℕ) : ℂ :=
  value (MvPolynomial.pderiv i P)

def coefficient (P : Probe) (n : ℕ) : ℂ :=
  ∑ i ∈ P.vars, gradient P i *
    (((-Real.log (n : ℝ)) ^ i.2 : ℝ) : ℂ) /
    (n : ℂ) ^ (2 * i.1 + 3)

def carrier (P : Probe) (z : ℂ) : ℂ :=
  ∑' n : ℕ, coefficient P (n+1) /
    (1 - z / ((n+1 : ℕ) : ℂ)^2)

def sineKernel (z : ℂ) : ℂ :=
  if z = 0 then 1 else
    Complex.sin ((Real.pi : ℂ) * Complex.sqrt z) /
      ((Real.pi : ℂ) * Complex.sqrt z)

def HBPlus (P : Probe) (z : ℂ) : ℂ :=
  sineKernel z * (1 + Complex.I * carrier P z)

def HBMinus (P : Probe) (z : ℂ) : ℂ :=
  sineKernel z * (1 - Complex.I * carrier P z)

def WeakHB (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.im → ‖star (f (star z))‖ ≤ ‖f z‖

def CX_01 : Prop :=
  ∀ P : Probe, P ≠ 0 → value P = 0 →
    WeakHB (HBPlus P) ∧ WeakHB (HBMinus P)

/-- Native receiver reused from the arithmetic RH harness. -/
theorem ozdi_of_nonvanishing
    (h : ∀ P : Probe, P ≠ 0 → value P ≠ 0) : OZDI.Statement := by
  unfold OZDI.Statement AlgebraicIndependent
  intro P Q he
  by_contra hn
  have hz : value (P - Q) = 0 := by
    unfold value
    rw [map_sub, he, sub_self]
  exact h (P - Q) (sub_ne_zero.mpr hn) hz

end SOLOBOLORH
