import GL2FixedGap.Spine.Index
import GL2FixedGap.Spine.Prefix

/-! Natural lower densities of strict gaps between absolute Hecke eigenvalues.
The native input comes from precisely the pair being counted. -/
set_option autoImplicit false
noncomputable section
namespace GL2FixedGap
open GL2Improvement.Native GL2PairingData GL2RankinSelbergProducts Filter
open scoped Topology

universe u
variable {K : Type u} [Field K] [NumberField K] (D : GL2Mismatch.Pair K)
  {s : Prop} {a b : ℝ}

/-- The denominator counts all finite places in (aX,bX]. For k = true the
numerators only use places of absolute residue degree one. -/
structure Profile (s : Prop) (a b : ℝ) (k : Bool) : Prop where
  total : ∀ {t c : ℝ}, TotalRow t c → c ≤ liminf (totalCount D k a b t) atTop
  both : ∀ {t c : ℝ}, DirRow t c →
    c ≤ liminf (forwardCount D k a b t) atTop ∧
    c ≤ liminf (reverseCount D k a b t) atTop
  equal : s → ∀ {t : ℝ}, 0 ≤ t →
    Tendsto (totalCount D k a b t) atTop (𝓝 (if t < 1 then 2/5 else 0)) ∧
    Tendsto (forwardCount D k a b t) atTop (𝓝 (if t < 1 then 1/5 else 0)) ∧
    Tendsto (reverseCount D k a b t) atTop (𝓝 (if t < 1 then 1/5 else 0))
  continuousBound : ¬s → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
    handBound t ≤ liminf (totalCount D k a b t) atTop
  handBoth : 1/54 ≤ liminf (forwardCount D k a b (3/8)) atTop ∧
    1/54 ≤ liminf (reverseCount D k a b (3/8)) atTop

/-- All 15 total bounds, 12 ordered pairs of bounds and the exact equal case. -/
theorem GL2_FIXED_GAP_NATURAL (h : NativePD D s)
    (ha : 0 ≤ a) (hab : a < b) (k : Bool) : Profile D s a b k := by
  constructor
  · intro t c hr
    obtain ⟨ht, ht1, hc, hp⟩ := hr.spec
    exact native_total D h ha hab k ht ht1 hc hp
  · intro t c hr
    obtain ⟨ht, ht1, hc, hp⟩ := hr.spec
    exact native_directions D h ha hab k ht ht1 hc hp
  · intro hs t ht
    exact equal_profile D h hs ha hab k ht
  · intro hs t ht ht1
    exact native_hand D h hs ha hab k ht ht1
  · exact native_hand_both D h ha hab k

/-- The project reduction supplies the record and determines its flag. -/
theorem GL2_FIXED_GAP_CRITERION (h : Criterion D)
    (ha : 0 ≤ a) (hab : a < b) (k : Bool) :
    Profile D (FirstAgree (x D) (y D)) a b k :=
  GL2_FIXED_GAP_NATURAL D
    ((GL2_NATIVE_PAIRING_REDUCED D (s := FirstAgree (x D) (y D))).mpr ⟨h, Iff.rfl⟩) ha hab k

end GL2FixedGap
end
