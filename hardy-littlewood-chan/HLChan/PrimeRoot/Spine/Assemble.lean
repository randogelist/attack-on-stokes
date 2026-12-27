import HLChan.PrimeRoot.Spine.Recover
import HLChan.PrimeRoot.Spine.Reference
import HLChan.PrimeRoot.Spine.WeightedMean
import HLChan.PrimeRoot.Spine.Widen
import HLChan.PrimeRoot.Spine.FixedLimit

/-!
Assembly at fixed order. Only the forward implication uses a
qualitative normalization. The fixed-pattern ratio does not use
the summation by parts transfer to the weighted moment.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.Composite194
open scoped Classical BigOperators Topology

namespace MasterPackage.HardyLittlewood.PrimeRoot

def PLAIN_SQUARES : Prop := ∀ k : ℕ, 2 ≤ k → PlainAt k

theorem fixed_implies_sparse {k : ℕ} (hk : 2 ≤ k) (hloc : LocalPrecision k)
    (h : FixedAt k 4) : SparseAt k :=
  (sparse_iff_roster hk).mpr (roster_of_fixed hk hloc (widen_fixed h))

theorem sparse_iff_fixed {k : ℕ} (hk : 2 ≤ k) (hloc : LocalPrecision k)
    (hm : CenterLimit k) : SparseAt k ↔ FixedAt k 4 :=
  ⟨fun h => fixed_of_spread hk hloc hm
    (spread_of_roster hk hloc ((sparse_iff_roster hk).mp h)),
    fixed_implies_sparse hk hloc⟩

theorem sparse_iff_fixed_of_aggregate {k : ℕ} (hk : 2 ≤ k) (hloc : LocalPrecision k)
    (ha : AggregateLimit k) : SparseAt k ↔ FixedAt k 4 :=
  sparse_iff_fixed hk hloc (centerLimit_of_aggregate (precision_positive hk hloc) hk ha)

theorem sparse_iff_plain {k : ℕ} (hk : 2 ≤ k) (hr : ReferenceBounds k)
    (ha : AggregateLimit k) : SparseAt k ↔ PlainAt k :=
  (sparse_iff_fixed_of_aggregate hk (precision_of_bounds hr) ha).trans
    (fixed_iff_plain (range_of_bounds hr))

theorem plain_implies_sparse {k : ℕ} (hk : 2 ≤ k) (hr : ReferenceBounds k)
    (h : PlainAt k) : SparseAt k :=
  fixed_implies_sparse hk (precision_of_bounds hr) ((fixed_iff_plain (range_of_bounds hr)).mpr h)

theorem all_lengths_of_sparse {k : ℕ} (hk : 2 ≤ k) (hloc : LocalPrecision k)
    (ha : AggregateLimit k) (h : SparseAt k) : FixedRatioAll k :=
  fixedRatioAll_of_fixed ((sparse_iff_fixed_of_aggregate hk hloc ha).mp h)

end MasterPackage.HardyLittlewood.PrimeRoot
