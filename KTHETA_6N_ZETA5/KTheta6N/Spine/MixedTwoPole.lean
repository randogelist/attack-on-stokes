import KTheta6N.Spine.KThetaHighMinorGain
import KTheta6N.Spine.KThetaHighQuotientMoments
import KTheta6N.Spine.ThirdActualMinor

/-!
Exact two-pole/background regrouping for an arbitrary 2 by 2 minor of the
actual frozen pencil. This is a candidate for external native Lean 4.33.0.
The estimate explicitly retains all mixed quotient--pole costs. It does not
assert a determinant bound or close any high-prime strip.
-/

open Polynomial
namespace KTheta.MixedTwoPole
noncomputable section

/-- A selected 2 by 2 minor of a square matrix. -/
def minor {h : ℕ} (M : Matrix (Fin h) (Fin h) ℚ[X])
    (i j k l : Fin h) : ℚ[X] := M i k * M j l - M i l * M j k

/-- Terms containing exactly one entry of each of Q and P in the minor. -/
def mixed {h : ℕ} (Q P : Matrix (Fin h) (Fin h) ℚ[X])
    (i j k l : Fin h) : ℚ[X] :=
  Q i k * P j l + P i k * Q j l - Q i l * P j k - P i l * Q j k

/-- Regroup by the number of pole contributions. This is the concrete
2-pole, 2-row case of the Cauchy--Binet regrouping needed in higher rank.
The quotient background is arbitrary. -/
theorem minor_quotient_plus_two_poles (n a b : ℕ)
    (Q : Matrix (Fin (6*n)) (Fin (6*n)) ℚ[X])
    (i j k l : Fin (6*n)) :
    minor (Q + HighRankOne.poleMatrix n a + HighRankOne.poleMatrix n b) i j k l =
      minor Q i j k l + mixed Q (HighRankOne.poleMatrix n a) i j k l +
      mixed Q (HighRankOne.poleMatrix n b) i j k l +
      minor (HighRankOne.poleMatrix n a + HighRankOne.poleMatrix n b) i j k l := by
  simp only [minor, mixed, Matrix.add_apply]
  ring

/-- The actual pole-vector entries are p-integral. -/
theorem pole_vector_integral (p a h : ℕ) [Fact p.Prime] (i : Fin h) :
    Apery.GV p (HighRankOne.poleVector a i) 0 := by
  exact Apery.GV.C (Phase5Tail.node_power_integral p a i.val)

/-- Every entry of an actual pole matrix inherits the weight's Gauss depth. -/
theorem pole_matrix_entry_depth (n p a : ℕ) [Fact p.Prime] (r : ℚ)
    (hw : Apery.GV p (HighRankOne.poleWeight n a) r)
    (i j : Fin (6*n)) :
    Apery.GV p (HighRankOne.poleMatrix n a i j) r := by
  have hi := pole_vector_integral p a (6*n) i
  have hj := pole_vector_integral p a (6*n) j
  have hp := (hw.mul hi).mul hj
  simpa only [HighRankOne.poleMatrix, Matrix.of_apply, add_zero] using hp

/-- A minor of a coefficientwise integral background is integral. -/
theorem background_minor_integral (p h : ℕ) [Fact p.Prime]
    (Q : Matrix (Fin h) (Fin h) ℚ[X])
    (hq : ∀ i j, Apery.GV p (Q i j) 0) (i j k l : Fin h) :
    Apery.GV p (minor Q i j k l) 0 := by
  unfold minor
  have h1 := (hq i k).mul (hq j l)
  have h2 := (hq i l).mul (hq j k)
  simpa only [zero_add] using h1.sub h2

/-- A mixed background/pole contribution carries the displayed pole depth.
No gain from a second pole is applied to this term. -/
theorem mixed_pole_depth (n p a : ℕ) [Fact p.Prime] (r : ℚ)
    (Q : Matrix (Fin (6*n)) (Fin (6*n)) ℚ[X])
    (hq : ∀ i j, Apery.GV p (Q i j) 0)
    (hw : Apery.GV p (HighRankOne.poleWeight n a) r)
    (i j k l : Fin (6*n)) :
    Apery.GV p (mixed Q (HighRankOne.poleMatrix n a) i j k l) r := by
  have hp : ∀ i j, Apery.GV p (HighRankOne.poleMatrix n a i j) r :=
    fun i j => pole_matrix_entry_depth n p a r hw i j
  have h1 : Apery.GV p (Q i k * HighRankOne.poleMatrix n a j l) r := by
    simpa only [zero_add] using (hq i k).mul (hp j l)
  have h2 : Apery.GV p (HighRankOne.poleMatrix n a i k * Q j l) r := by
    simpa only [add_zero] using (hp i k).mul (hq j l)
  have h3 : Apery.GV p (Q i l * HighRankOne.poleMatrix n a j k) r := by
    simpa only [zero_add] using (hq i l).mul (hp j k)
  have h4 : Apery.GV p (HighRankOne.poleMatrix n a i l * Q j k) r := by
    simpa only [add_zero] using (hp i l).mul (hq j k)
  exact ((h1.add h2).sub h3).sub h4

/-- Under separate bounds for the two pole weights, and collision of their
nodes, the total 2 by 2 minor has every common lower bound t shown below.
The conditions t ≤ ra and t ≤ rb are essential mixed-term costs. -/
theorem background_two_poles_depth (n p a b : ℕ) [Fact p.Prime]
    (Q : Matrix (Fin (6*n)) (Fin (6*n)) ℚ[X])
    (hq : ∀ i j, Apery.GV p (Q i j) 0)
    (ra rb t : ℚ)
    (ha : Apery.GV p (HighRankOne.poleWeight n a) ra)
    (hb : Apery.GV p (HighRankOne.poleWeight n b) rb)
    (hd : Apery.VG p (Family.node b - Family.node a) 1)
    (ht0 : t ≤ 0) (hta : t ≤ ra) (htb : t ≤ rb)
    (htpair : t ≤ ra + rb + 2)
    (i j k l : Fin (6*n)) (hij : i.val ≤ j.val) (hkl : k.val ≤ l.val) :
    Apery.GV p (minor (Q + HighRankOne.poleMatrix n a +
      HighRankOne.poleMatrix n b) i j k l) t := by
  rw [minor_quotient_plus_two_poles]
  have h0 := (background_minor_integral p (6*n) Q hq i j k l).mono ht0
  have h1 := (mixed_pole_depth n p a ra Q hq ha i j k l).mono hta
  have h2 := (mixed_pole_depth n p b rb Q hq hb i j k l).mono htb
  have h3 : Apery.GV p (minor (HighRankOne.poleMatrix n a +
      HighRankOne.poleMatrix n b) i j k l) t := by
    apply Apery.GV.mono _ htpair
    exact HighMinorGain.two_pole_matrix_minor_depth n p a b i j k l hij hkl hd
      ra rb ha hb
  exact ((h0.add h1).add h2).add h3

/-- The frozen quotient background meets the integrality requirement over
the entire third band, at every actual matrix entry. -/
theorem actual_quotient_matrix_integral (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 16*n < 3*p) :
    ∀ i j, Apery.GV p (HighRankOne.quotientMatrix n i j) 0 := by
  intro i j
  have hi := i.isLt
  have hj := j.isLt
  have hk : i.val+j.val ≤ 12*n-2 := by omega
  simpa only [HighRankOne.quotientMatrix, Matrix.of_apply] using
    Apery.GV.C (HighQuotientMoments.quotientMoment_third_band n p _ hn hp hk)

/-- In the protected part of the third band, the integral quotient
background plus the actual complementary pole pair has 2-by-2 minor depth
at least -2. The result retains the mixed terms and does not include other
poles or imply the full determinant budget. -/
theorem protected_pair_with_quotient_depth (n p s : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Finset.Icc 1 (8*n-p)) (hprotect : s ≤ n)
    (i j k l : Fin (6*n)) (hij : i.val ≤ j.val) (hkl : k.val ≤ l.val) :
    Apery.GV p (minor (HighRankOne.quotientMatrix n +
      HighRankOne.poleMatrix n (p-s) + HighRankOne.poleMatrix n (p+s)) i j k l) (-2) := by
  have hpoles := ThirdBandGeometry.offset_poles n p s h16 h8 hs
  have ha := Finset.mem_Icc.mp hpoles.2
  have hord := ThirdBandGeometry.offset_order n p s h16 h8 hs
  have hlowpole := CustomHigh.lowPole_integral n p (p-s) hn (by omega) (by omega) hord.2.2.1
  have hres := ThirdActualMinor.protected_low_residue_depth n p s hn h16 h8 hs hprotect
  have hlow : Apery.GV p (HighRankOne.poleWeight n (p-s)) 3 := by
    simpa only [HighRankOne.poleWeight, add_zero] using Apery.GV.C_mul hres hlowpole
  have hhigh := ThirdActualMinor.protected_high_weight_depth n p s hn h16 h8 hs hprotect
  have hsum : (p-s)+(p+s) < p^2 :=
    Normalization.Profile.frozen_high_pole_sum_lt_square n p (p-s) (p+s)
      hn (by omega) ha.2 (Finset.mem_Icc.mp hpoles.1).2
  have hdiv : p ∣ (p-s)+(p+s) := by
    refine ⟨2, ?_⟩
    omega
  have hnode := HighMinorGain.node_depth_of_sum_collision p (p-s) (p+s) hsum hdiv
  exact background_two_poles_depth n p (p-s) (p+s)
    (HighRankOne.quotientMatrix n) (actual_quotient_matrix_integral n p hn h16)
    3 (-2) (-2) hlow hhigh hnode (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) i j k l hij hkl

end
end KTheta.MixedTwoPole
