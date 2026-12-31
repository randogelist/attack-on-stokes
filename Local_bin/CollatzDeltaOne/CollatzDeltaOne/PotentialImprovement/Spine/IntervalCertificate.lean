import CollatzDeltaOne.PotentialImprovement.Spine.AnalyticTangent
import CollatzDeltaOne.PotentialImprovement.Spine.Point

open MeasureTheory intervalIntegral

namespace CollatzDeltaOne.PotentialImprovement

theorem intervalCertificate
    (P d b c : ℕ) (s : ℝ → ℝ) (lo hi v g : ℝ)
    (hP : 0 < P) (hlo : lo ≤ hi)
    (hs : IntervalIntegrable s volume lo hi)
    (hd : (d : ℝ)/P ≤ hi-lo)
    (hb : (b : ℝ)/P ≤ v)
    (hc : (c : ℝ)/P ≤ g)
    (hline : ∀ x ∈ Set.Icc lo hi, v+g*(hi-x) ≤ s x) :
    (integerLower P d b c : ℝ)/P ≤ ∫ x in lo..hi, s x := by
  exact (localCertificate P d b c (hi-lo) v g hP hd hb hc).trans
    (tangentIntegral s lo hi v g hlo hs hline)

end CollatzDeltaOne.PotentialImprovement
