import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Completion
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.LogDeriv

/-!
# WX-05. Reflection at the two evaluation points

The completed equation is supplied only on the open strip. Analytic
uniqueness extends it to both exterior points. No normalization of the
nonzero multiplier is needed for logarithmic derivatives.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology ComplexConjugate

theorem mirror_twice (s : ℂ) : mirror (mirror s) = s := by
  simp [mirror]

theorem mirror_sub (z w : ℂ) : mirror z - mirror w = -conj (z - w) := by
  simp only [mirror, map_sub, map_one]
  ring

theorem mirror_dist (z : ℂ) : dist (mirror z) ((1 : ℂ)/2) = dist z ((1 : ℂ)/2) := by
  have hc : mirror ((1 : ℂ)/2) = (1 : ℂ)/2 := by
    simp only [mirror, map_sub, map_div₀, map_one, map_ofNat]
    ring
  have h := mirror_sub z ((1 : ℂ)/2)
  rw [hc] at h
  rw [dist_eq_norm, h, norm_neg, Complex.norm_conj, dist_eq_norm]

def reflectedValue (f : ℂ → ℂ) (s : ℂ) : ℂ := conj (f (mirror s))

theorem reflected_deriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) (s : ℂ) :
    HasDerivAt (reflectedValue f) (-conj (deriv f (mirror s))) s := by
  have h := (hf (mirror s)).hasDerivAt.conj_conj
  have hm : conj (mirror s) = 1 - s := by simp [mirror]
  rw [hm] at h
  have hd := h.comp s ((hasDerivAt_id' s).const_sub (1 : ℂ))
  rw [mul_neg, mul_one] at hd
  exact hd

theorem reflected_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (reflectedValue f) :=
  fun s => (reflected_deriv hf s).differentiableAt

namespace Completion

variable {H : StripLFamily} {m : H.Object} (C : Completion H m)

theorem diff : Differentiable ℂ C.J :=
  fun z => (C.entire z (Set.mem_univ _)).differentiableAt

theorem equation_global : C.J = fun s => C.ω * reflectedValue C.J s := by
  obtain ⟨p, hp, _⟩ := H.nonzero m
  have ha : Differentiable ℂ (fun s => C.ω * reflectedValue C.J s) :=
    (reflected_diff C.diff).const_mul _
  refine C.entire.eq_of_eventuallyEq (fun s _ => ha.analyticAt s) (z₀ := p) ?_
  filter_upwards [strip_open.mem_nhds hp] with s hs
  exact C.equation s hs

theorem logDeriv_mirror (s : ℂ) :
    logDeriv C.J (mirror s) = -conj (logDeriv C.J s) := by
  have h := congrArg (fun f : ℂ → ℂ => logDeriv f (mirror s)) C.equation_global
  change logDeriv C.J (mirror s) = logDeriv (fun z => C.ω * reflectedValue C.J z) (mirror s) at h
  refine h.trans ?_
  rw [logDeriv_const_mul _ _ C.nonzero, logDeriv_apply, (reflected_deriv C.diff _).deriv,
    reflectedValue, mirror_twice, logDeriv_apply, map_div₀, neg_div]

def partner (s : Mark H m) : Mark H m :=
  ⟨mirror s.val, (C.zero_iff _).mp (C.mirror_zero ((C.zero_iff _).mpr s.property))⟩

theorem partner_twice (s : Mark H m) : C.partner (C.partner s) = s :=
  Subtype.ext (mirror_twice s.val)

theorem mem_disk (R : ℝ) (s : Mark H m) :
    s ∈ C.disk R ↔ dist s.val ((1 : ℂ)/2) ≤ R :=
  (C.disk_finite R).mem_toFinset

theorem partner_mem (R : ℝ) (s : Mark H m) :
    C.partner s ∈ C.disk R ↔ s ∈ C.disk R := by
  rw [C.mem_disk, C.mem_disk]
  change dist (mirror s.val) _ ≤ R ↔ _
  rw [mirror_dist]

end Completion

end Secondgen.Admission.OddURH.WX05

end
