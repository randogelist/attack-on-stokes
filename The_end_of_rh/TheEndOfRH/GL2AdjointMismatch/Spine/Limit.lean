import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Lower limits for a positive average with a vanishing discarded mass. -/

set_option autoImplicit false

open Filter
open scoped Topology

namespace GL2Mismatch

/-- The total mass controls the upper bound needed for the real liminf. -/
theorem bounded_of_le_tendsto {α : Type*} {l : Filter α} {d m : α → ℝ}
    (hm : Tendsto m l (𝓝 1)) (h : ∀ᶠ i in l, d i ≤ m i) :
    IsBoundedUnder (· ≤ ·) l d :=
  hm.isBoundedUnder_le.mono_le h

/-- The first two inputs are the adjoint square and the mixed pairing.
The discarded mass may depend on the averaging parameter. -/
theorem two_ninths_liminf {α : Type*} {l : Filter α} [l.NeBot]
    {a b d e : α → ℝ} (ha : Tendsto a l (𝓝 2)) (hb : Tendsto b l (𝓝 0))
    (he : Tendsto e l (𝓝 0))
    (hd : ∀ᶠ i in l, 3 * a i - 2 * b i ≤ 27 * (d i + e i))
    (hu : IsBoundedUnder (· ≤ ·) l d) : (2 : ℝ) / 9 ≤ liminf d l := by
  let g : α → ℝ := fun i => (1 / 9) * a i - (2 / 27) * b i - e i
  have hg : Tendsto g l (𝓝 ((1 / 9) * 2 - (2 / 27) * 0 - 0)) :=
    ((ha.const_mul (1 / 9 : ℝ)).sub (hb.const_mul (2 / 27 : ℝ))).sub he
  have hgd : ∀ᶠ i in l, g i ≤ d i := by
    refine hd.mono fun i hi => ?_
    dsimp only [g]
    linarith only [hi]
  calc
    (2 : ℝ) / 9 = (1 / 9) * 2 - (2 / 27) * 0 - 0 := by norm_num
    _ = liminf g l := hg.liminf_eq.symm
    _ ≤ liminf d l :=
      liminf_le_liminf hgd hg.isBoundedUnder_ge hu.isCoboundedUnder_ge

end GL2Mismatch
