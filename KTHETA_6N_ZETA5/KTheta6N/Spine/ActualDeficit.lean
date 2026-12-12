import KTheta6N.Spine.DeficitMesh
import KTheta6N.Spine.ScaledMesh

/-!
Exact floor-threshold formulas for the actual middle-prime profile.
These candidate lemmas preserve strict and weak inequalities at jumps.
They do not establish the full deficit mesh estimate, finite certificate
semantics, or prime-sum limit. No Lean execution has been performed.
-/

namespace KTheta.ActualDeficit
noncomputable section

/-- The fractional coordinate relative to the integer floor. -/
def fracCoord (x : ℝ) : ℝ := x - ((⌊x⌋ : ℤ) : ℝ)

theorem fracCoord_nonneg (x : ℝ) : 0 ≤ fracCoord x := by
  unfold fracCoord
  linarith [Int.floor_le x]

theorem fracCoord_lt_one (x : ℝ) : fracCoord x < 1 := by
  unfold fracCoord
  linarith [Int.lt_floor_add_one x]

/-- For a displacement in [0,1), the lower translated floor loses exactly
one when and only when the displacement strictly exceeds the fraction. -/
theorem floor_sub_threshold (x u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (⌊x-u⌋ : ℤ) = (⌊x⌋ : ℤ) - if fracCoord x < u then 1 else 0 := by
  have hx1 := Int.floor_le x
  have hx2 := Int.lt_floor_add_one x
  by_cases h : fracCoord x < u
  · rw [if_pos h]
    apply Int.floor_eq_iff.mpr
    constructor <;> push_cast <;> unfold fracCoord at h <;> linarith
  · rw [if_neg h]
    simp only [sub_zero]
    have h' : u ≤ fracCoord x := le_of_not_gt h
    apply Int.floor_eq_iff.mpr
    constructor <;> unfold fracCoord at h' <;> linarith

/-- The upper translated floor gains one at the weak threshold. -/
theorem floor_add_threshold (x u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (⌊x+u⌋ : ℤ) = (⌊x⌋ : ℤ) + if 1-fracCoord x ≤ u then 1 else 0 := by
  have hx1 := Int.floor_le x
  have hx2 := Int.lt_floor_add_one x
  by_cases h : 1-fracCoord x ≤ u
  · rw [if_pos h]
    apply Int.floor_eq_iff.mpr
    constructor <;> push_cast <;> unfold fracCoord at h <;> linarith
  · rw [if_neg h]
    simp only [add_zero]
    have h' : u < 1-fracCoord x := lt_of_not_ge h
    apply Int.floor_eq_iff.mpr
    constructor <;> unfold fracCoord at h' <;> linarith

/-- Exact representation of the actual signed-residue count, valid at the
thresholds as well as between them. -/
theorem ordinary_count_thresholds (x u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    NextProof.Rate.ordinaryCount x u =
      2*(⌊x⌋ : ℤ) + 1 - (if fracCoord x < u then 1 else 0) +
        (if 1-fracCoord x ≤ u then 1 else 0) := by
  unfold NextProof.Rate.ordinaryCount
  rw [floor_sub_threshold x u hu0 hu1, floor_add_threshold x u hu0 hu1]
  ring

/-- On the profile's half interval the upper threshold is absent whenever
the fractional coordinate lies in the lower half. -/
theorem ordinary_count_lower_half (x u : ℝ) (hu0 : 0 ≤ u) (hu : u < 1/2)
    (hfrac : fracCoord x ≤ 1/2) :
    NextProof.Rate.ordinaryCount x u =
      2*(⌊x⌋ : ℤ) + 1 - (if fracCoord x < u then 1 else 0) := by
  have hnot : ¬ 1-fracCoord x ≤ u := by linarith
  rw [ordinary_count_thresholds x u hu0 (by linarith), if_neg hnot]
  ring

/-- On the profile's half interval the lower threshold is absent whenever
the fractional coordinate lies in the upper half. -/
theorem ordinary_count_upper_half (x u : ℝ) (hu0 : 0 ≤ u) (hu : u < 1/2)
    (hfrac : 1/2 < fracCoord x) :
    NextProof.Rate.ordinaryCount x u =
      2*(⌊x⌋ : ℤ) + 1 + (if 1-fracCoord x ≤ u then 1 else 0) := by
  have hnot : ¬ fracCoord x < u := by linarith
  rw [ordinary_count_thresholds x u hu0 (by linarith), if_neg hnot]
  ring

/-- Direction of the sole possible half-interval jump in one count. -/
def countDirection (x : ℝ) : ℤ := if fracCoord x ≤ 1/2 then -1 else 1

/-- The event preserves the exact strict/weak convention at its threshold. -/
def countEvent (x u : ℝ) : ℤ :=
  if fracCoord x ≤ 1/2 then (if fracCoord x < u then 1 else 0)
  else (if 1-fracCoord x ≤ u then 1 else 0)

/-- One actual count has exactly the claimed one-event representation on
the relevant half-open integration interval. -/
theorem ordinary_count_one_event (x u : ℝ) (hu0 : 0 ≤ u) (hu : u < 1/2) :
    NextProof.Rate.ordinaryCount x u =
      2*(⌊x⌋ : ℤ) + 1 + countDirection x * countEvent x u := by
  by_cases h : fracCoord x ≤ 1/2
  · rw [ordinary_count_lower_half x u hu0 hu h]
    simp only [countDirection, countEvent, if_pos h] <;> ring
  · have hh : 1/2 < fracCoord x := lt_of_not_ge h
    rw [ordinary_count_upper_half x u hu0 hu hh]
    simp only [countDirection, countEvent, if_neg h, one_mul] <;> ring

/-- The zero-displacement offset in the actual continuum deficit. -/
def baseOffset (x : ℝ) : ℤ :=
  NextProof.Rate.level x - 5*(2*(⌊x⌋ : ℤ)+1) + (2*(⌊8*x⌋ : ℤ)+1)

/-- Exact two-event formula before applying the nonlinear deficit function.
The two events are for x and 8x; this statement is valid at their jump
points and does not assume that the two thresholds are distinct. -/
theorem ordinary_deficit_two_events (x u : ℝ) (hu0 : 0 ≤ u) (hu : u < 1/2) :
    NextProof.Rate.ordinaryDeficit x u =
      NextProof.Rate.progressionDeficit
        (baseOffset x - 5*countDirection x*countEvent x u +
          countDirection (8*x)*countEvent (8*x) u) := by
  unfold NextProof.Rate.ordinaryDeficit
  rw [ordinary_count_one_event x u hu0 hu, ordinary_count_one_event (8*x) u hu0 hu]
  congr 1
  unfold baseOffset
  ring

/-- Exact finite threshold expression for the actual integer-valued
continuum deficit. The nonlinear progression function is applied after the
two signed-residue counts have been reconstructed. -/
theorem ordinary_deficit_thresholds (x u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    NextProof.Rate.ordinaryDeficit x u =
      NextProof.Rate.progressionDeficit
        (NextProof.Rate.level x -
          5*(2*(⌊x⌋ : ℤ) + 1 - (if fracCoord x < u then 1 else 0) +
            (if 1-fracCoord x ≤ u then 1 else 0)) +
          (2*(⌊8*x⌋ : ℤ) + 1 - (if fracCoord (8*x) < u then 1 else 0) +
            (if 1-fracCoord (8*x) ≤ u then 1 else 0))) := by
  unfold NextProof.Rate.ordinaryDeficit
  rw [ordinary_count_thresholds x u hu0 hu1,
    ordinary_count_thresholds (8*x) u hu0 hu1]

end
end KTheta.ActualDeficit
