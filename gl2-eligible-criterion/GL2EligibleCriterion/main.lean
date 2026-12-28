import GL2EligibleCriterion.Spine.Assembly

/-!
The forward implication in the native graph. Both arithmetic inputs
appear explicitly. No construction of the global automorphic theory is
claimed here. Eligibility retains exactly the parent definition.
-/
set_option autoImplicit false
noncomputable section
namespace GL2RankinSelbergProducts.Forward
open GL2Improvement.Native GL2PairingData GL2FixedGap Filter

universe u v w
variable {K : Type u} [Field K] [NumberField K] {A : Type v} {B : Type w}
  (D : GL2Mismatch.Pair K) {T : LiftMap K A B}

theorem GL2_ELIGIBLE_CRITERION (F : Transfer T) (P : ScalarData T D) :
    Eligible T D → Criterion D :=
  BX10 F P

/-- This reverse implication is restricted to the four-cusp locus. -/
theorem GL2_FOUR_CUSP_CRITERION (F : Transfer T) (P : ScalarData T D) (hc : FourCusps T D) :
    Criterion D ↔ T.ad D.left ≠ T.ad D.right :=
  ⟨adjoints_ne F hc, fun ne => BX10 F P ⟨hc.1, hc.2, ne⟩⟩

theorem GL2_ELIGIBLE_NATIVE (F : Transfer T) (P : ScalarData T D) (h : Eligible T D) :
    NativePD D (FirstAgree (x D) (y D)) :=
  (GL2_NATIVE_PAIRING_REDUCED D).mpr ⟨GL2_ELIGIBLE_CRITERION D F P h, Iff.rfl⟩

theorem GL2_ELIGIBLE_FLAG (F : Transfer T) (P : ScalarData T D) (h : Eligible T D)
    (s : Prop) : NativePD D s ↔ (s ↔ T.sym D.left = T.sym D.right) := by
  constructor
  · intro hp
    exact (native_flag D hp).trans (fourth_iff F P h).symm
  · intro hs
    exact (GL2_NATIVE_PAIRING_REDUCED D).mpr
      ⟨GL2_ELIGIBLE_CRITERION D F P h, hs.trans (fourth_iff F P h)⟩

theorem GL2_ELIGIBLE_FIXED_GAP (F : Transfer T) (P : ScalarData T D) (h : Eligible T D)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k : Bool) :
    GL2FixedGap.Profile D (FirstAgree (x D) (y D)) a b k :=
  GL2_FIXED_GAP_CRITERION D (GL2_ELIGIBLE_CRITERION D F P h) ha hab k

theorem GL2_ELIGIBLE_FIFTH_STRICT (F : Transfer T) (P : ScalarData T D) (h : Eligible T D)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k : Bool) :
    2/9 < liminf (totalCount D k a b (1/5)) atTop ∧
    7 - 4 * Real.sqrt 3 < liminf (forwardCount D k a b (1/5)) atTop ∧
    7 - 4 * Real.sqrt 3 < liminf (reverseCount D k a b (1/5)) atTop :=
  GL2_FIXED_GAP_FIFTH_STRICT D (GL2_ELIGIBLE_CRITERION D F P h) ha hab k

/-- A self-pair cannot be eligible for a single assignment of lifts. -/
theorem self_not_eligible (e : D.left = D.right) (T : LiftMap K A B) : ¬ Eligible T D :=
  fun h => h.2.2 (congrArg T.ad e)

/-- Negative control for the unlinked abstract parent predicate.
Arbitrary labels can pass it even when the native criterion is impossible. -/
theorem bare_eligible_insufficient (e : D.left = D.right) :
    ∃ L : Lifts Bool Bool, L.Eligible ∧ ¬ Criterion D := by
  let L : Lifts Bool Bool := ⟨true, false, true, true, fun _ => True, fun _ => True⟩
  refine ⟨L, ⟨⟨True.intro, True.intro⟩, ⟨True.intro, True.intro⟩, ?_⟩, ?_⟩
  · change true ≠ false
    decide
  · intro hc
    obtain ⟨s, hp⟩ := (native_exists_iff D).mpr hc
    exact self_obstruction D e s hp

end GL2RankinSelbergProducts.Forward
end
