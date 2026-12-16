import OZDI.Spine.Receiver
import Mathlib

noncomputable section
namespace CX01OZDI
abbrev Index := ℕ × ℕ
abbrev Poly := MvPolynomial Index ℚ
def evalP : Poly →ₐ[ℚ] ℂ := MvPolynomial.aeval OZDI.jet
def Relation (p : Poly) : Prop := evalP p = 0
def gradient (p : Poly) (i : Index) : ℂ := evalP (MvPolynomial.pderiv i p)
end CX01OZDI
