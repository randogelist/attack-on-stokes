import FrontierArchive.Crown.SuperdyadicFine

namespace Superdyadic

open Filter
open scoped Topology BigOperators

/--
The six superdyadic anchoring properties for the blocks

    I_j = [X_j, X_{j+1}).

SD2 is represented by the exact finite partition together with
pairwise disjointness. SD4 and SD6 use a uniform epsilon formulation,
equivalent to saying the supremum over all subsets A tends to zero.
-/
structure AnchorProperties (X : ℕ → ℕ) : Prop where
  /-- SD1: X_{j+1} = 2^(X_j). -/
  sd1 :
    ∀ j, X (j + 1) = 2 ^ X j

  /-- SD2: the previous blocks partition [X_0, X_j). -/
  sd2_partition :
    ∀ j, PreviousBlocks X j = Finset.Ico (X 0) (X j)

  /-- SD2 disjointness. -/
  sd2_disjoint :
    ∀ ⦃i k : ℕ⦄, i ≠ k → Disjoint (Block X i) (Block X k)

  /-- SD3: previous counting mass / current counting mass tends to zero. -/
  sd3 :
    Tendsto (fun j => previousCountingRatio X j) atTop (𝓝 0)

  /-- SD4: counting density at X_{j+1} uniformly localizes to I_j. -/
  sd4 :
    UniformlyVanishes
      (fun j (A : Set ℕ) => globalCountingDensity X A j - blockCountingDensity X A j)

  /-- SD5: previous harmonic mass / current harmonic mass tends to zero. -/
  sd5 :
    Tendsto (fun j => previousHarmonicRatio X j) atTop (𝓝 0)

  /-- SD6: harmonic density at X_{j+1} uniformly localizes to I_j. -/
  sd6 :
    UniformlyVanishes
      (fun j (A : Set ℕ) => globalHarmonicDensity X A j - blockHarmonicDensity X A j)

/--
SUPERDYADIC ANCHOR.

If

    X_0 >= 4,
    X_{j+1} = 2^(X_j),

then the associated superdyadic blocks satisfy SD1--SD6.
-/
theorem superdyadic_anchor
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j) :
    AnchorProperties X := by
  refine
    {
      sd1 := hrec
      sd2_partition := superdyadic_partition X hX0 hrec
      sd2_disjoint := superdyadic_blocks_disjoint X hX0 hrec
      sd3 := counting_old_mass_vanishes X hX0 hrec
      sd4 := counting_localizes_uniformly X hX0 hrec
      sd5 := harmonic_old_mass_vanishes X hX0 hrec
      sd6 := harmonic_localizes_uniformly X hX0 hrec
    }

#print axioms Superdyadic.superdyadic_anchor

end Superdyadic
