import CollatzDeltaOne.PrimeTransfer.Prices.Bounds
import CollatzDeltaOne.PrimeTransfer.Frontier14.Eventual
import CollatzDeltaOne.PrimeTransfer.Frontier14.Timed

noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Frontier14
open Filter Topology Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-!
Preserve all conclusions of Prices.narrow_bounds for the very same
ordinary density. The two Frontier 14 implications have separate inputs.
No new route, price, or visit estimate is postulated as an axiom.
-/

abbrev TimedPlan := Prefix.Plan 292 18439

/-- All visits and source charges refer to the same maximizing book. -/
structure Ordinary where
  plan : Eventual.Plan
  success : ∀ y ∈ plan.S, hit y
  price : sourceYield * 3^531 / routeCost ≤ plan.value
  visits : Eventual.Visits plan

def Ordinary.of_bids (a : Eventual.Plan) (hs : ∀ y ∈ a.S, hit y)
    (bid : ℕ → ℝ) (hy : sourceYield ≤ ∑ y ∈ a.S, Prices.sourceMass y * bid y)
    (hb : ∀ y ∈ a.S, bid y ≤ priceCap * a.pool.best a.E 287 y)
    (hv : Eventual.Visits a) : Ordinary :=
  ⟨a,hs,Eventual.funded a bid hy hb,hv⟩

structure Deadlines where
  plan : TimedPlan
  price : Timed.mass ≤ plan.value
  visits : Timed.Paid plan.receivers

theorem prefix_density {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) (a : Ordinary) :
    1.2137081072 / 2^36359 < δ :=
  Eventual.lower hd a.plan a.success a.price a.visits

/-- No small-cutoff bridge is required to pass to the limit. -/
theorem timed_density {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) (a : Deadlines) :
    3 * 1.5605473023 / 2^37717 ≤ δ :=
  Timed.lower hd a.plan.separate a.plan.heights (a.price.trans a.plan.mass) a.visits

theorem fast_count (a : Deadlines) (hb : Timed.Bridge) (N : ℕ) (hn : 4 ≤ N) :
    1.5605473023 * (N:ℝ) / 2^37717 < Prices.Intervals.D N :=
  Timed.bound a.plan.separate a.plan.heights (a.price.trans a.plan.mass) a.visits hb N hn

/-- One unconditional limit and lower bounds, then four implications.
The count convention includes the upper endpoint X. -/
theorem assembled :
    ∃ δ : ℝ, Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X+1):ℝ)/(X:ℝ))
        atTop (𝓝 δ) ∧ δ ≤ 1 ∧
      Positive.Windows.NarrowBound.bound ≤ δ ∧
      1 / (10:ℝ)^((10:ℕ)^59713633576152076177) < δ ∧
      (∀ p : ℕ, (∀ N : ℕ, 4 ≤ N → N ≤ 2^p * Prices.Intervals.D N) → 3 / (2:ℝ)^p ≤ δ) ∧
      (Prices.Route Prices.certifiedGrid Prices.SourceProof.sampleSet →
        1.54281805130709276 / 2^36840 < δ) ∧
      (Nonempty Deadlines → 3 * 1.5605473023 / 2^37717 ≤ δ) ∧
      (Nonempty Ordinary → 1.2137081072 / 2^36359 < δ) := by
  obtain ⟨δ,hd,hu,hl,hi,hp⟩ := Prices.narrow_bounds
  obtain ⟨η,he,_,hη⟩ := Positive.Windows.NarrowBound.natural_density
  have limit : Tendsto share atTop (𝓝 δ) := hd
  refine ⟨δ,hd,hu,hl,he.trans_eq (tendsto_nhds_unique hη hd),hi,hp,?_,?_⟩
  · rintro ⟨a⟩
    exact timed_density limit a
  · rintro ⟨a⟩
    exact prefix_density limit a

#print axioms Prefix.Trie.correct
#print axioms Prefix.Pool.prefilter_eq
#print axioms Prefix.Plan.mass
#print axioms Prefix.Plan.screened
#print axioms Eventual.yield_of_layers
#print axioms Ordinary.of_bids
#print axioms prefix_density
#print axioms timed_density
#print axioms fast_count
#print axioms assembled

end CollatzDeltaOne.PrimeTransfer.Frontier14
end
