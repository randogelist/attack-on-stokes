import KTheta6N.Spine.KThetaThirdBandResidueDepth
import KTheta6N.Spine.KThetaThirdBandRegularizedPoles
import KTheta6N.Spine.KThetaHighRankOne

/-! Concrete residue bounds applied to the regularized third-band poles.
Candidate proofs pending external Lean compilation and theorem-level audit.
The unregularized pole sums and determinant bound remain open. -/

open Finset Polynomial
open scoped BigOperators
namespace KTheta.ThirdBandRegularizedDepth
noncomputable section

/-- Every actual regularized high pole term has depth at least -2. -/
theorem high_pole_term (n p a k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (ha : a ∈ Family.poles n) (hpa : p < a) :
    Apery.GV p
      (TailPoleSum.poleTerm n a k +
        C ((Family.residue n a * Family.node a ^ k) * ((a : ℚ)^4 / (p : ℚ)^5))) (-2) := by
  have hap := Finset.mem_Icc.mp ha
  exact ThirdBandRegularizedPoles.regularized_weighted_poleTerm n p a k hn
    (by omega) hpa (by omega) (-2)
    (ThirdBandResidueDepth.high_residue_depth n p a hn h16 h8 ha hpa)

/-- Summing all actual regularized high pole terms retains the uniform
    -2 bound without any residue-depth premise. -/
theorem high_pole_sum (n p k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n) :
    Apery.GV p
      (∑ a ∈ (Family.poles n).filter (fun a => p < a),
        (TailPoleSum.poleTerm n a k +
          C ((Family.residue n a * Family.node a ^ k) *
            ((a : ℚ)^4 / (p : ℚ)^5)))) (-2) := by
  apply ThirdBandRegularizedPoles.regularized_high_pole_sum n p k hn h16 (-2)
  intro a ha
  have ha' := Finset.mem_filter.mp ha
  exact ThirdBandResidueDepth.high_residue_depth n p a hn h16 h8 ha'.1 ha'.2

/-- At protected offsets the regularized term has depth at least three. -/
theorem protected_high_pole_term (n p s k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) (hprotect : s ≤ n) :
    Apery.GV p
      (TailPoleSum.poleTerm n (p+s) k +
        C ((Family.residue n (p+s) * Family.node (p+s) ^ k) *
          (((p+s : ℕ) : ℚ)^4 / (p : ℚ)^5))) 3 := by
  have hs' := Finset.mem_Icc.mp hs
  exact ThirdBandRegularizedPoles.regularized_weighted_poleTerm n p (p+s) k hn
    (by omega) (by omega) (by omega) 3
    (ThirdBandResidueDepth.protected_high_residue_depth n p s hn h16 h8 hs hprotect)

/-- Each actual high-pole scalar in the third band has depth at least -7. -/
theorem high_pole_weight (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (ha : a ∈ Family.poles n) (hpa : p < a) :
    Apery.GV p (HighRankOne.poleWeight n a) (-7) := by
  have ha' := Finset.mem_Icc.mp ha
  have h := Apery.GV.C_mul
    (ThirdBandResidueDepth.high_residue_depth n p a hn h16 h8 ha hpa)
    (CustomHigh.poleValue_depth n p a hn (by omega) (by omega) ha'.2)
  convert h using 1 <;> norm_num [HighRankOne.poleWeight]

/-- A protected high-pole scalar has the sharper depth -2. -/
theorem protected_high_pole_weight (n p s : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) (hprotect : s ≤ n) :
    Apery.GV p (HighRankOne.poleWeight n (p+s)) (-2) := by
  have hs' := Finset.mem_Icc.mp hs
  have h := Apery.GV.C_mul
    (ThirdBandResidueDepth.protected_high_residue_depth n p s hn h16 h8 hs hprotect)
    (CustomHigh.poleValue_depth n p (p+s) hn (by omega) (by omega) (by omega))
  convert h using 1 <;> norm_num [HighRankOne.poleWeight]

end
end KTheta.ThirdBandRegularizedDepth
