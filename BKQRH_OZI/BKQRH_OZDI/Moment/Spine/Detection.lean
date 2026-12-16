import BKQRH_OZDI.Moment.Spine.Support
namespace BKQRH_OZDI.Moment
-- Finite separation receiver for normalized extremal-atom estimates.
-- The native infinite-series asymptotic must be proved separately.
theorem extremal_gap (v a e : ℝ)
    (h : |v-a| ≤ e) (hg : e < |a|) : v ≠ 0 :=
  BKQRH_OZDI.Asymptotic.separation v a e h hg
theorem domination_contradiction (v a e d : ℝ)
    (h : |v-a| ≤ e) (hd : |v| ≤ d)
    (hg : e+d < |a|) : False := by
  have ht : |a| ≤ |v-a| + |v| := by
    calc
      |a| = |v - (v-a)| := by congr 1 <;> ring
      _ ≤ |v| + |v-a| := abs_sub _ _
      _ = |v-a| + |v| := add_comm _ _
  linarith
end BKQRH_OZDI.Moment
