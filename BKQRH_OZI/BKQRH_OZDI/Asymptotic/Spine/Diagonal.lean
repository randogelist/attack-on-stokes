import BKQRH_OZDI.Asymptotic.Spine.Hierarchy
namespace BKQRH_OZDI.Asymptotic
-- Explicit finite bound interface, not a proof of the Ball–Rivoal estimate.
theorem diagonal_gap (x y tail decay : ℝ)
    (h : |x-y| ≤ tail + decay)
    (hg : tail + decay < |y|) : x ≠ 0 :=
  separation x y (tail + decay) h hg
-- Pending: uniform joint n,K estimates, coefficient height,
-- elimination of low indices, and fixed-probe readout.
end BKQRH_OZDI.Asymptotic
