import Erdos128Transfer.Spine.FiniteProfiles
import Erdos128Transfer.Spine.PentagonCounts
import Erdos128Transfer.Spine.PetersenCounts
import Erdos128Transfer.Spine.Equilibrium

/-! Erdős 128, Hitman #26. Source candidate only.
The first theorem is independent of test certificates. The second
proves strict descent when a test fires. No claim of test coverage. -/
namespace Erdos128Transfer
variable {ι : Type*} [Fintype ι]

theorem complementary_halves (G : Graph ι) (w : ι → ℝ) (hw : 0 ≤ w) :
    ∃ z, 0 ≤ z ∧ z ≤ w ∧ mass z = mass w / 2 ∧
      G.cost z + G.cost (w-z) ≤ (mass w)^2 / 16 :=
  G.bisection hw

theorem main (G : Graph ι) {w x : ι → ℝ} (hw : mass w = 1)
    (hx : Half w x) (hq : 1/50 < G.cost x) (htest : G.Test w x) :
    ∃ u v, Graph.Move w x u v ∧
      G.cost u + G.cost v + G.pair x (v-u) < G.pair u v :=
  G.transfer_of_test hw hx hq htest

/-- Independent of equilibrium. A failed transfer imposes (32)
on every balanced block and rules out all tests for this half. -/
theorem residual (G : Graph ι) {w x : ι → ℝ} (hw : mass w = 1)
    (hx : Half w x) (hq : 1/50 < G.cost x) (hn : ¬ G.Strict24 w x) :
    (¬ G.Test w x) ∧
    (∀ a b r, G.Blocks w a b r →
      G.pair a b ≤ G.pair a w - 2*G.cost x + (1/2 - mass a)^2 / 4) ∧
    ((∀ i, G.degree w i = 1/3) → ∀ i, G.outsideVariance w i < 9/800) := by
  refine ⟨fun h => hn (main G hw hx hq h), fun _ _ _ hd => G.necessary32 hw hx hd hn, ?_⟩
  intro hr i
  exact lt_of_not_ge fun hi => hn (G.variance_transfer hw hx hr hq i hi)

/-- A per-graph finite condition on (20) and (24) suffices even at odd
order. No condition on the parity or the minimum degree is used. -/
theorem finite_to_integer [Nonempty ι] (H : SimpleGraph ι) (ht : NoTriangle H)
    (descend : ∀ k ∈ allowed (uniform ι),
      1/50 < (ofSimple H ht).cost (atIndex (uniform ι) k) →
      (ofSimple H ht).Local20 (uniform ι) (atIndex (uniform ι) k) →
      (ofSimple H ht).Strict24 (uniform ι) (atIndex (uniform ι) k)) :
    SparseSubset H := by
  obtain ⟨y,hy,hc⟩ :=
    ((ofSimple H ht).finite_escape_iff uniform_nonneg uniform_mass).mpr descend
  exact integer_of_half H ht hy hc

open Pentagon.Counts in
/-- The ten feasible trials and their incidence estimates now come
from the block weights. The partition and error budget are inputs. -/
theorem integer_pentagon (H : SimpleGraph ι) (ht : NoTriangle H)
    (W : Fin 5 → ι → ℝ) (hw : ∀ i, 0 ≤ W i)
    (htotal : ∀ v, ∑ i, W i v = 160 * uniform ι v)
    (hs : Sizes (size W))
    (h27 : (∑ i, inside (ofSimple H ht) W i) + (∑ i, chord (ofSimple H ht) W i) ≤
      (5/32 + 1/31) * (∑ i, lost (ofSimple H ht) W i)) :
    SparseSubset H := by
  obtain ⟨y, hy, hc⟩ := sparse_of_partition (ofSimple H ht) W hw htotal hs h27
  exact integer_of_half H ht hy hc

theorem integer_petersen (H : SimpleGraph ι) (ht : NoTriangle H)
    (p : Petersen.Counts.Data ((ofSimple H ht).profileCost (uniform ι))) :
    SparseSubset H := by
  obtain ⟨y, hy, hc⟩ := (ofSimple H ht).sparse_petersen_counts p
  exact integer_of_half H ht hy hc

end Erdos128Transfer
