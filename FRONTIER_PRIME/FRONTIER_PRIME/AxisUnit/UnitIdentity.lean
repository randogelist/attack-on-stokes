import FRONTIER_PRIME.AxisUnit.Synthesis
import FRONTIER_PRIME.AxisUnit.Comparison

/-! Recover the exact unit-interval identity from positive even samples. -/

namespace FrontierPrime.AU
open TheEndOfRH UC
set_option autoImplicit false

theorem unit_of_axis {m n : ℕ} {F : DedekindContinuation (ES.KField m n)}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (h : AxisIdentity F) : UnitIdentity F := by
  obtain ⟨G, a, b, hc, hg, hr⟩ := synthesis hm hn h
  let r := rCount m n
  let c := cCount m n
  let d := ES.logDiscK m n
  let A := intercept r c d
  let D := fun t => G t - comparison r c t
  have hD : ContinuousOn D (Set.Icc 0 1) := hc.sub (comparison_cont r c)
  have he (k : ℕ) : scale k * moment k D =
      (s k + 1) * (a - A) + s k * (b + A - slope r) := by
    unfold D
    rw [moment_sub k hc (comparison_cont r c), mul_sub, hg, comparison_moment r c k d]
    dsimp only [sampledAxis, A, d, r, c]
    ring
  intro v hv
  have heq := affine_null hD _ _ he v hv
  unfold D at heq
  rw [read_sub, comparison_read r c v hv, sub_eq_zero] at heq
  have hsum := hr v hv
  rw [heq] at hsum
  exact hsum

end FrontierPrime.AU
