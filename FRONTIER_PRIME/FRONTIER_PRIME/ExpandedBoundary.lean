import FRONTIER_PRIME.Euler.BoundaryGrowth
import FRONTIER_PRIME.Euler.ThreePoint

/-! No boundary zeros other than the excluded point s = 1.
The assertion is about any given continuation, and needs no zero-line law. -/
namespace FrontierPrime.Expanded
open TheEndOfRH
set_option autoImplicit false

theorem continuation_nonzero_ge_one (K : Type) [Field K] [NumberField K]
    (F : DedekindContinuation K) {z : ℂ} (hz : 1 ≤ z.re) (hne : z ≠ 1) :
    F.value z ≠ 0 := by
  rcases hz.eq_or_lt with he | h
  · have hrep : (1 : ℂ) + (z.im : ℂ) * Complex.I = z := by
      simpa only [← he, Complex.ofReal_one] using Complex.re_add_im z
    have him : z.im ≠ 0 := by
      intro hi
      apply hne
      rw [hi, Complex.ofReal_zero, zero_mul, add_zero] at hrep
      exact hrep.symm
    intro hzero
    exact boundary_absurd K F him (by rw [hrep, hzero]) (continuation_triple K F z.im)
  · exact continuation_nonzero_right K F h

end FrontierPrime.Expanded
