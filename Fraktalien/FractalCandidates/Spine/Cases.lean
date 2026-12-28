import FractalCandidates.Spine.Projection
import FractalCandidates.Spine.Scale

/-!
BX08. Exact interval components in two directions. After one digit the
tail is a full interval. Sorting the six translates leaves either one
central gap or a symmetric pair of gaps.
-/

noncomputable section
open Set
namespace FractalCandidates

/-- Inner endpoint of the positive component at u = 2/5. -/
def twoEdge : ℝ := (3/10) * w 0 - S 1

/-- Right endpoint of the central component at u = 3/5. -/
def threeMid : ℝ := (1/5) * w 0 + S 1

/-- Inner endpoint of the positive outer component at u = 3/5. -/
def threeEdge : ℝ := (4/5) * w 0 - S 1

theorem threshold_bracket : threshold 0 < 3/5 ∧ 3/5 < threshold 1 := by
  constructor
  · rw [threshold, div_lt_iff₀ (scale.wpos 0)]
    change 2 * S 1 < 3 / 5 * (S 0 - S 1)
    linarith only [ZetaScale.first_ratio]
  · rw [threshold, lt_div_iff₀ (scale.wpos 1)]
    change 3 / 5 * (S 1 - S 2) < 2 * S 2
    linarith only [ZetaScale.second_ratio]

theorem two_order : 0 < twoEdge ∧ twoEdge < S 0 := by
  unfold twoEdge w
  constructor <;> linarith only [ZetaScale.first_ratio, scale.pos 1]

theorem three_order : 0 < threeMid ∧ threeMid < threeEdge ∧ threeEdge < S 0 := by
  unfold threeMid threeEdge w
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [ZetaScale.first_ratio, scale.pos 1]

private theorem six_intervals {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hg : max u (1-u) = 3/5) (x : ℝ) :
    x ∈ normalized u 0 ↔ ∃ i, x - w 0 * pd u i ∈ Icc (-S 1) (S 1) := by
  have ht := filled scale hu 1 (hg.le.trans threshold_bracket.2.le)
  rw [normalized_step scale u 0 x]
  simp only [zero_add, ht]

set_option maxHeartbeats 800000 in
/-- At u = 2/5 the digit indices in increasing order are 3, 2, 1, 4, 5, 0.
The middle spacing, between indices 1 and 4, is the only one above
the first threshold. -/
theorem two_components :
    normalized (2/5) 0 = Icc (-S 0) (-twoEdge) ∪ Icc twoEdge (S 0) := by
  have hw := scale.wpos 0
  have ht : w 0 < 4 * S 1 := scale.upper 0
  have hs : S 0 = w 0 + S 1 := by unfold w; ring
  ext x
  rw [six_intervals (by norm_num [Set.mem_Icc] : (2/5 : ℝ) ∈ Icc 0 1)
      (by norm_num [max_def]), Set.mem_union]
  unfold twoEdge
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    all_goals
      norm_num [pd, Set.mem_Icc] at hi
      obtain ⟨hl,hr⟩ := hi
      first
        | left; constructor <;> linarith
        | right; constructor <;> linarith
  · rintro (⟨hl,hr⟩ | ⟨hl,hr⟩)
    · by_cases h₁ : x ≤ -w 0 + S 1
      · refine ⟨3, ?_⟩
        simp only [pd, Matrix.cons_val, Set.mem_Icc] <;> constructor <;> linarith
      by_cases h₂ : x ≤ -(7/10) * w 0 + S 1
      · refine ⟨2, ?_⟩
        simp only [pd, Matrix.cons_val, Set.mem_Icc] <;> constructor <;> linarith
      refine ⟨1, ?_⟩
      simp only [pd, Matrix.cons_val, Set.mem_Icc] <;> constructor <;> linarith
    · by_cases h₁ : x ≤ (3/10) * w 0 + S 1
      · refine ⟨4, ?_⟩
        simp only [pd, Matrix.cons_val, Set.mem_Icc] <;> constructor <;> linarith
      by_cases h₂ : x ≤ (7/10) * w 0 + S 1
      · refine ⟨5, ?_⟩
        simp only [pd, Matrix.cons_val, Set.mem_Icc] <;> constructor <;> linarith
      refine ⟨0, ?_⟩
      simp only [pd, Matrix.cons_val, Set.mem_Icc] <;> constructor <;> linarith

set_option maxHeartbeats 800000 in
/-- At u = 3/5 the three pairs (3,2), (1,4), (5,0) form the
components in increasing order. -/
theorem three_components :
    normalized (3/5) 0 = Icc (-S 0) (-threeEdge) ∪
      (Icc (-threeMid) threeMid ∪ Icc threeEdge (S 0)) := by
  have hw := scale.wpos 0
  have ht : w 0 < 4 * S 1 := scale.upper 0
  have hs : S 0 = w 0 + S 1 := by unfold w; ring
  ext x
  rw [six_intervals (by norm_num [Set.mem_Icc] : (3/5 : ℝ) ∈ Icc 0 1)
      (by norm_num [max_def]), Set.mem_union, Set.mem_union]
  unfold threeEdge threeMid
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i
    all_goals
      norm_num [pd, Set.mem_Icc] at hi
      obtain ⟨hl,hr⟩ := hi
      first
        | left; constructor <;> linarith
        | right; left; constructor <;> linarith
        | right; right; constructor <;> linarith
  · rintro (⟨hl,hr⟩ | ⟨hl,hr⟩ | ⟨hl,hr⟩)
    · by_cases h : x ≤ -w 0 + S 1
      · refine ⟨3, ?_⟩
        simp only [pd, Matrix.cons_val, Set.mem_Icc] <;> constructor <;> linarith
      refine ⟨2, ?_⟩
      simp only [pd, Matrix.cons_val, Set.mem_Icc] <;> constructor <;> linarith
    · by_cases h : x ≤ -(1/5) * w 0 + S 1
      · refine ⟨1, ?_⟩
        simp only [pd, Matrix.cons_val, Set.mem_Icc] <;> constructor <;> linarith
      refine ⟨4, ?_⟩
      simp only [pd, Matrix.cons_val, Set.mem_Icc] <;> constructor <;> linarith
    · by_cases h : x ≤ (4/5) * w 0 + S 1
      · refine ⟨5, ?_⟩
        simp only [pd, Matrix.cons_val, Set.mem_Icc] <;> constructor <;> linarith
      refine ⟨0, ?_⟩
      simp only [pd, Matrix.cons_val, Set.mem_Icc] <;> constructor <;> linarith

structure CasesSpec : Prop where
  bracket : threshold 0 < 3/5 ∧ 3/5 < threshold 1
  orderTwo : 0 < twoEdge ∧ twoEdge < S 0
  orderThree : 0 < threeMid ∧ threeMid < threeEdge ∧ threeEdge < S 0
  two : normalized (2/5) 0 = Icc (-S 0) (-twoEdge) ∪ Icc twoEdge (S 0)
  three : normalized (3/5) 0 = Icc (-S 0) (-threeEdge) ∪
    (Icc (-threeMid) threeMid ∪ Icc threeEdge (S 0))

theorem bx08_cases : CasesSpec :=
  ⟨threshold_bracket, two_order, three_order, two_components, three_components⟩

end FractalCandidates

end
