import HLChan.Signed599.Spine.Reverse

/-!
# Signed arithmetic criterion (599)

The proposition has no input functions or free parameters. Its finite
predicate uses precisely the numerator and denominator of the filtered
rational sum. The two reductions involving Chan still take the explicit
paper estimates in Signed599.Inputs. Their types remain visible here.
-/

set_option autoImplicit false
noncomputable section
open Filter MasterPackage.ChallengerDefinitions
open scoped Classical

namespace MasterPackage.HardyLittlewood

/-- Long consecutive runs of indices with a witness in each sufficiently
late block. See §147.1 in the Chan mean-square note, revision 34. -/
def CX_SIGNED_599 : Prop := Signed599.Statement

open Signed599 ChanEndpoints

theorem signed599_quantifiers :
    CX_SIGNED_599 ↔
      ∀ L : ℕ, 0 < L → ∃ a : ℕ, 1 ≤ a ∧ ∀ j : ℕ, j < L →
        ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → ∀ u : ℕ, u < blockCount (a+j) h →
          ∃ N ∈ block (a+j) h u,
            (V599 (a+j) N).num.toNat ^ (a+j+1) ≤
              (V599 (a+j) N).den ^ (a+j+1) * lengthX (a+j) N := by
  simp only [CX_SIGNED_599, Statement, Thick, Success, EventuallyHits,
    Filter.eventually_atTop, Pass]

/-- A consequence of just (599), without any comparison hypothesis. -/
theorem DENSE_BLOCKS_OF_SIGNED599 (h : CX_SIGNED_599) (ε : ℝ) (he : 0 < ε) :
    DenseIndices (fun i => EventuallyHits i fun N =>
      (V599 i N : ℝ) ≤ (lengthX i N : ℝ) ^ ε) :=
  dense_small_exponents h he

/-- In the reverse direction each fixed positive index eventually passes
at every sample, even without the recovery estimate. -/
theorem ALL_SAMPLES_599_OF_CHAN (pruning : Pruning) (masks : Mask549)
    (rows : ∀ s : ℕ, Level s → AllRows s) (h : CX_CHAN_MS) :
    ∀ i : ℕ, 0 < i → ∀ᶠ N : ℕ in atTop, Pass i (lengthX i N) (V599 i N) :=
  fun _ hi => pruning.eventually_pass (signed_cost masks rows h) hi

theorem SIGNED599_OF_CHAN (pruning : Pruning) (masks : Mask549)
    (rows : ∀ s : ℕ, Level s → AllRows s) (h : CX_CHAN_MS) : CX_SIGNED_599 :=
  statement_of_all_samples (ALL_SAMPLES_599_OF_CHAN pruning masks rows h)

theorem SIGNED599_IFF_CHAN (a : Signed599.Inputs) :
    CX_SIGNED_599 ↔ CX_CHAN_MS :=
  ⟨chan_of_statement a, SIGNED599_OF_CHAN a.pruning a.masks a.rows⟩

theorem SIGNED599_IFF_WX01 (a : Signed599.Inputs) :
    CX_SIGNED_599 ↔ WX01 :=
  (SIGNED599_IFF_CHAN a).trans CX_CHAN_MS_IFF_WX01

theorem HARDY_LITTLEWOOD_OF_SIGNED599 (a : Signed599.Inputs) (h : CX_SIGNED_599) :
    ShiftPattern.HardyLittlewoodFixedShiftConjecture ∧ PrimeTupleAsymptotic :=
  HARDY_LITTLEWOOD_OF_WX01 ((SIGNED599_IFF_WX01 a).mp h)

#check CX_SIGNED_599
#check Signed599.Inputs.mk
#check HARDY_LITTLEWOOD_OF_SIGNED599
#print axioms signed599_quantifiers
#print axioms DENSE_BLOCKS_OF_SIGNED599
#print axioms ALL_SAMPLES_599_OF_CHAN
#print axioms SIGNED599_IFF_WX01
#print axioms HARDY_LITTLEWOOD_OF_SIGNED599

end MasterPackage.HardyLittlewood
end
