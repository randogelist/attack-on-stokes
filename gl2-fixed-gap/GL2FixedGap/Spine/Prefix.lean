import GL2FixedGap.Spine.Native
import GL2FixedGap.Spine.Rows.T1_5
import GL2FixedGap.Spine.Rows.D1_5

/-! A direct path to the fifth-gap bounds using only two numerical rows. -/
set_option autoImplicit false
noncomputable section
namespace GL2FixedGap
open GL2Improvement.Native GL2PairingData GL2RankinSelbergProducts Filter
open scoped Topology

universe u
variable {K : Type u} [Field K] [NumberField K] (D : GL2Mismatch.Pair K)
  {s : Prop} {a b : ℝ}

/-- The headline gap is 1/5 in unsquared absolute values. -/
theorem GL2_FIXED_GAP_FIFTH (h : NativePD D s)
    (ha : 0 ≤ a) (hab : a < b) (k : Bool) :
    977899/4000000 ≤ liminf (totalCount D k a b (1/5)) atTop ∧
    72489/1000000 ≤ liminf (forwardCount D k a b (1/5)) atTop ∧
    72489/1000000 ≤ liminf (reverseCount D k a b (1/5)) atTop := by
  constructor
  · exact native_total D (t := 1/5) (c := 977899/4000000)
      h ha hab k (by norm_num) (by norm_num) (by norm_num) Rows.T1_5.certifiedRow
  · exact native_directions D (t := 1/5) (c := 72489/1000000)
      h ha hab k (by norm_num) (by norm_num) (by norm_num) Rows.D1_5.certifiedRow

/-- Only the analytic criterion for the given pair is needed here.
The choice of the agreement flag does not enter the conclusion. -/
theorem GL2_FIXED_GAP_FIFTH_CRITERION (h : Criterion D)
    (ha : 0 ≤ a) (hab : a < b) (k : Bool) :
    977899/4000000 ≤ liminf (totalCount D k a b (1/5)) atTop ∧
    72489/1000000 ≤ liminf (forwardCount D k a b (1/5)) atTop ∧
    72489/1000000 ≤ liminf (reverseCount D k a b (1/5)) atTop := by
  obtain ⟨flag, hp⟩ := (GL2RankinSelbergProducts.native_exists_iff D).mpr h
  exact GL2_FIXED_GAP_FIFTH D (s := flag) hp ha hab k

/-- Compare the three lower limits to the numerical benchmarks.
All three events retain the strict gap of one fifth. -/
theorem GL2_FIXED_GAP_FIFTH_STRICT (h : Criterion D)
    (ha : 0 ≤ a) (hab : a < b) (k : Bool) :
    2/9 < liminf (totalCount D k a b (1/5)) atTop ∧
    7 - 4 * Real.sqrt 3 < liminf (forwardCount D k a b (1/5)) atTop ∧
    7 - 4 * Real.sqrt 3 < liminf (reverseCount D k a b (1/5)) atTop := by
  obtain ⟨ht, hf, hr⟩ := GL2_FIXED_GAP_FIFTH_CRITERION D h ha hab k
  have hs : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
    by_contra! hle
    have hu := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hu
    norm_num at hu
  have ht' : (2 : ℝ) / 9 < 977899 / 4000000 := by norm_num
  have hd : 7 - 4 * Real.sqrt 3 < 72489 / 1000000 := by linarith only [hs]
  exact ⟨ht'.trans_le ht, hd.trans_le hf, hd.trans_le hr⟩

end GL2FixedGap
end
