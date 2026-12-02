/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace OverflowResidueRH

/-- 🌟🌟🌟 **PROVED — finite-fiber regrouping criterion for nonnegative
real series.**

This is the summability engine needed for the Riemann-von Mangoldt side:
partition a nonnegative family into finite fibers, dominate the `tsum` of
each fiber by a summable sequence, and the original family is summable. -/
theorem summable_of_nonneg_fiber_tsum_le
    {ι : Type*}
    (bin : ι → ℕ)
    {f : ι → ℝ} {majorant : ℕ → ℝ}
    (hf_nonneg : ∀ i, 0 ≤ f i)
    (hfiber : ∀ n : ℕ, {i : ι | bin i = n}.Finite)
    (hmajorant : Summable majorant)
    (hfiber_le :
      ∀ n : ℕ,
        (∑' i : {i : ι // bin i = n}, f i) ≤ majorant n) :
    Summable f := by
  classical
  refine (Equiv.sigmaFiberEquiv bin).summable_iff.mp ?_
  change Summable (fun p : Sigma (fun n => {i // bin i = n}) => f p.2.1)
  apply (summable_sigma_of_nonneg (f := fun p : Sigma (fun n => {i // bin i = n}) => f p.2.1)
    fun p => hf_nonneg p.2.1).mpr
  constructor
  · intro n
    let : Fintype {i // bin i = n} := (hfiber n).fintype
    exact (hasSum_fintype _).summable
  · exact Summable.of_nonneg_of_le (fun n => tsum_nonneg fun i => hf_nonneg i.1)
      hfiber_le hmajorant

end OverflowResidueRH
