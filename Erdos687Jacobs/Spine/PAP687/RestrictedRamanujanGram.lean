import Spine.PAP687.RamanujanLocalGram

/-!
PAP-687 prelean: exact split of the rough-number Ramanujan Gram
into the full-residue main Gram and its CRT discrepancy.

This is the actual D185 remainder interface. No distribution
estimate for the rough set is assumed.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {B : Type*} [Fintype B]

/-- Ramanujan packet attached to a residue center. -/
variable (packet : B → ℤ → ℝ)

/-- Actual restricted Gram over a finite rough population. -/
def restrictedRamanujanGram
    (S : Finset ℤ) (b b' : B) : ℝ :=
  ∑ n ∈ S, packet b n * packet b' n

/-- Full-residue normalized Gram, scaled by the population size. -/
def fullBoxMainGram
    (N : ℕ) (K : B → B → ℝ) (b b' : B) : ℝ :=
  (N : ℝ) * K b b'

/-- Exact rough-number CRT discrepancy. -/
def roughCRTDiscrepancy
    (S : Finset ℤ) (N : ℕ) (K : B → B → ℝ) (b b' : B) : ℝ :=
  restrictedRamanujanGram packet S b b' -
    fullBoxMainGram N K b b'

/-- D185 exact decomposition: actual Gram = full-box main + discrepancy. -/
theorem restrictedGram_eq_main_add_discrepancy
    (S : Finset ℤ) (N : ℕ) (K : B → B → ℝ) (b b' : B) :
    restrictedRamanujanGram packet S b b' =
      fullBoxMainGram N K b b' +
        roughCRTDiscrepancy packet S N K b b' := by
  simp [roughCRTDiscrepancy]

/-- Uniform entrywise discrepancy envelope, the first receiver
for the restricted Gram error matrix. -/
structure RoughGramEntryBound
    (S : Finset ℤ) (N : ℕ) (K : B → B → ℝ) where
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  estimate : ∀ b b',
    |roughCRTDiscrepancy packet S N K b b'| ≤ bound

end Erdos687Jacobs.Spine.PAP687
