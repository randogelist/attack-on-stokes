import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Arch

/-!
# WX-05. Reflect the boundary polynomials

For P supported on Re s = 1 the reflected factor is a unit on the
open right half-plane. Pairing doubles the list of points but leaves
the analytic order at each original boundary point unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology ComplexConjugate

def mate (P : Polynomial ℂ) : Polynomial ℂ :=
  (P.map (starRingEnd ℂ)).comp (1 - Polynomial.X)

def paired (P : Polynomial ℂ) : Polynomial ℂ := P * mate P

def OnBoundary (P : Polynomial ℂ) : Prop :=
  ∀ s : ℂ, P.eval s = 0 → s.re = 1

theorem mate_eval (P : Polynomial ℂ) (s : ℂ) :
    (mate P).eval s = conj (P.eval (mirror s)) := by
  rw [mate, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  have he : conj (mirror s) = 1 - s := by simp [mirror]
  rw [← he, Polynomial.eval_map_apply]

theorem paired_mirror (P : Polynomial ℂ) (s : ℂ) :
    conj ((paired P).eval (mirror s)) = (paired P).eval s := by
  simp only [paired, Polynomial.eval_mul, mate_eval, map_mul, mirror_twice]
  simp [mul_comm]

namespace OnBoundary

variable {P : Polynomial ℂ}

theorem ne (h : OnBoundary P) {s : ℂ} (hs : s.re ≠ 1) : P.eval s ≠ 0 :=
  fun hz => hs (h s hz)

theorem mate_ne (h : OnBoundary P) {s : ℂ} (hs : 0 < s.re) : (mate P).eval s ≠ 0 := by
  have hn := h.ne (s := mirror s) (by rw [mirror_re]; linarith)
  rw [mate_eval]
  simpa using hn

theorem paired_roots (h : OnBoundary P) (s : ℂ) (hs : 0 < s.re)
    (hz : (paired P).eval s = 0) : s.re = 1 := by
  rw [paired, Polynomial.eval_mul] at hz
  exact h s ((mul_eq_zero.mp hz).resolve_right (h.mate_ne hs))

theorem paired_order (h : OnBoundary P) {s : ℂ} (hs : 0 < s.re) :
    analyticOrderAt (fun z => (paired P).eval z) s =
      analyticOrderAt (fun z => P.eval z) s := by
  have he : (fun z => (paired P).eval z) =
      (fun z => P.eval z) * (fun z => (mate P).eval z) := by
    funext z
    exact Polynomial.eval_mul
  have ha := (mate P).differentiable.analyticAt s
  rw [he, analyticOrderAt_mul (P.differentiable.analyticAt s) ha,
    ha.analyticOrderAt_eq_zero.mpr (h.mate_ne hs), add_zero]

theorem high (h : OnBoundary P) : ∀ᶠ T : ℝ in atTop, ∀ s : ℂ, |s.im| = T → P.eval s ≠ 0 := by
  have hp : P ≠ 0 := by
    intro he
    exact h.ne (s := 2) (by norm_num) (by simp [he])
  exact polynomial_high hp

end OnBoundary

end Secondgen.Admission.OddURH.WX05

end
