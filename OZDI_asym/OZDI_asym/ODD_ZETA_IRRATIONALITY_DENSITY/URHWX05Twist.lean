import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05CircleGrowth
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# WX-05. Why the growth or normalization condition matters

Multiplication by exp((s-1/2)²) leaves the marked divisor and the
functional equation intact. It adds 2B to the full reading at B.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology ComplexConjugate

def quadraticUnit (s : ℂ) : ℂ := Complex.exp ((s - 1/2)^2)

theorem quadraticUnit_ne (s : ℂ) : quadraticUnit s ≠ 0 := Complex.exp_ne_zero _

theorem quadraticUnit_diff : Differentiable ℂ quadraticUnit := by
  unfold quadraticUnit
  fun_prop

theorem quadraticUnit_mirror (s : ℂ) : conj (quadraticUnit (mirror s)) = quadraticUnit s := by
  unfold quadraticUnit
  rw [← Complex.exp_conj, map_pow, map_sub, mirror, Complex.conj_conj]
  congr 1
  simp only [map_div₀, map_one, map_ofNat]
  ring

theorem quadraticUnit_log (s : ℂ) : logDeriv quadraticUnit s = 2 * (s - 1/2) := by
  have hd : HasDerivAt quadraticUnit (quadraticUnit s * (2 * (s - 1/2))) s := by
    unfold quadraticUnit
    simpa using (((hasDerivAt_id' s).sub_const ((1 : ℂ)/2)).fun_pow 2).cexp
  rw [logDeriv_apply, hd.deriv, mul_div_cancel_left₀ _ (quadraticUnit_ne s)]

namespace Completion

variable {H : StripLFamily} {m : H.Object} (C : Completion H m)

def twist : Completion H m where
  J := fun z => C.J z * quadraticUnit z
  entire := fun z _ => (C.diff.mul quadraticUnit_diff).analyticAt z
  identify := {
    analytic := fun z _ => (C.diff.mul quadraticUnit_diff).analyticAt z
    factor := fun z => C.identify.factor z * quadraticUnit z
    regular := fun z hz => (C.identify.regular z hz).mul (quadraticUnit_diff.analyticAt z)
    nonzero := fun z hz => mul_ne_zero (C.identify.nonzero z hz) (quadraticUnit_ne z)
    samples := by
      obtain ⟨p, hp, _⟩ := H.nonzero m
      refine ⟨p, hp, Eventually.frequently ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (strip_open.mem_nhds hp)] with z hz
      change C.J z * quadraticUnit z = C.identify.factor z * quadraticUnit z * H.value m z
      rw [C.identify.eq hz, Pi.mul_apply]
      ring
  }
  inside := fun z hz => C.inside z ((mul_eq_zero.mp hz).resolve_right (quadraticUnit_ne z))
  ω := C.ω
  nonzero := C.nonzero
  equation := by
    intro z hz
    change C.J z * quadraticUnit z = C.ω * conj (C.J (mirror z) * quadraticUnit (mirror z))
    rw [C.equation z hz, map_mul, quadraticUnit_mirror, mul_assoc]

theorem twist_full (j : ℕ) : C.twist.full j = C.full j + 2 * oddAnchor j := by
  let a := shift (oddAnchor j : ℂ)
  change (logDeriv (fun z => C.J z * quadraticUnit z) a).re =
    (logDeriv C.J a).re + 2 * oddAnchor j
  rw [logDeriv_mul a (C.anchor_ne_zero j) (quadraticUnit_ne a) (C.diff a) (quadraticUnit_diff a),
    quadraticUnit_log, Complex.add_re]
  simp [a, shift, Complex.mul_re]

theorem twist_no_diskLimit (h : C.DiskLimit) : ¬ C.twist.DiskLimit := by
  intro ht
  have he := C.full_unique C.twist h ht 0
  rw [C.twist_full] at he
  linarith [oddAnchor_pos 0]

theorem twist_no_growth (h : C.CircleGrowth) : ¬ C.twist.CircleGrowth :=
  fun ht => C.twist_no_diskLimit (C.diskLimit_of_growth h) (C.twist.diskLimit_of_growth ht)

end Completion

end Secondgen.Admission.OddURH.WX05

end
