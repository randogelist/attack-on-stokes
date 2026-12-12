import KTheta6N.Spine.KThetaHighMinorGain
import KTheta6N.Spine.KThetaThirdBandResidueDepth

/-!
Actual third-band pole weights and collision minors.  These lemmas combine
previously audited high-pole numerator/denominator bounds with the concrete
pole-value and collision-minor theorems. They are candidates for the external
Windows Lean build, and do not prove the full determinant bound.
-/

open Polynomial Finset
namespace KTheta.ThirdActualMinor
noncomputable section

/-- Every entry of the actual quotient matrix is integral in the whole
third band. This supplies the regular background for future mixed-minor
estimates; it does not control mixed determinants on its own. -/
theorem quotient_matrix_entry_integral (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (i j : Fin (6*n)) :
    Apery.GV p (HighRankOne.quotientMatrix n i j) 0 := by
  have hi := i.isLt
  have hj := j.isLt
  have hk : i.val + j.val ≤ 12*n-2 := by omega
  simpa only [HighRankOne.quotientMatrix, Matrix.of_apply] using
    Apery.GV.C (HighQuotientMoments.quotientMoment_third_band n p _ hn h16 hk)

/-- An arbitrary retained high pole in the third band has pole-weight depth
at least -7: the residue costs at most 2 and the pole value at most 5. -/
theorem high_weight_depth (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (ha : a ∈ Family.poles n) (hpa : p < a) :
    Apery.GV p (HighRankOne.poleWeight n a) (-7) := by
  have hres := ThirdBandResidueDepth.high_residue_depth n p a hn h16 h8 ha hpa
  have ha' := Finset.mem_Icc.mp ha
  have hpole := CustomHigh.poleValue_depth n p a hn (by omega) (by omega) ha'.2
  have h := Apery.GV.C_mul hres hpole
  norm_num1 at h
  simpa only [HighRankOne.poleWeight] using h

/-- Protected high offsets gain four powers from the numerator. Combined
with the pole-value cost, the actual polynomial weight has depth at least -2. -/
theorem protected_high_weight_depth (n p s : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) (hprotect : s ≤ n) :
    Apery.GV p (HighRankOne.poleWeight n (p+s)) (-2) := by
  have hpoles := ThirdBandGeometry.offset_poles n p s h16 h8 hs
  have ha := Finset.mem_Icc.mp hpoles.1
  have hres := ThirdBandResidueDepth.protected_high_residue_depth n p s hn h16 h8 hs hprotect
  have hpole := CustomHigh.poleValue_depth n p (p+s) hn (by omega) (by omega) ha.2
  have h := Apery.GV.C_mul hres hpole
  norm_num1 at h
  simpa only [HighRankOne.poleWeight] using h

/-- At a protected low pole p−s, the only colliding retained pole is
p+s. The potential third cluster member s lies below the retained range. -/
theorem protected_low_node_charge (n p s b : ℕ)
    (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) (hprotect : s ≤ n)
    (hb : b ∈ Family.poles n) (hne : p-s ≠ b) :
    Middle.nodeCharge p (p-s) b = if b=p+s then 1 else 0 := by
  have hpoles := ThirdBandGeometry.offset_poles n p s h16 h8 hs
  have hord := ThirdBandGeometry.offset_order n p s h16 h8 hs
  have hb' := Finset.mem_Icc.mp hb
  have hdiff : (if p-s < b then b-(p-s) else p-s-b) ≠ p := by
    split_ifs <;> omega
  have hsum : (p-s+b=p ∨ p-s+b=2*p ∨ p-s+b=3*p) ↔ b=p+s := by omega
  rw [HighCollisionArithmetic.nodeCharge_above_four n p (p-s) b
    (by omega) hpoles.2 hb hne]
  simp only [hdiff, if_false, hsum, zero_add]

/-- The protected low pole has exactly one p-factor in its residue
 denominator, namely the collision with the high pole. -/
theorem protected_low_residue_den_depth (n p s : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) (hprotect : s ≤ n) :
    padicValRat p (Middle.residueDen n (p-s)) = 1 := by
  classical
  have hpoles := ThirdBandGeometry.offset_poles n p s h16 h8 hs
  have hord := ThirdBandGeometry.offset_order n p s h16 h8 hs
  have hps : p+s ∈ (Family.poles n).erase (p-s) := by
    apply Finset.mem_erase.mpr
    exact ⟨by omega, hpoles.1⟩
  rw [Middle.residueDen_depth n p (p-s) hpoles.2
    (Normalization.Profile.frozen_high_square_separation n p hn (by omega))]
  unfold Middle.residueCharge
  calc
    (∑ b ∈ (Family.poles n).erase (p-s), Middle.nodeCharge p (p-s) b) =
        ∑ b ∈ (Family.poles n).erase (p-s), (if b=p+s then (1 : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro b hb
      have hb' := Finset.mem_erase.mp hb
      exact protected_low_node_charge n p s b h16 h8 hs hprotect hb'.2 (Ne.symm hb'.1)
    _ = 1 := by simp [hps]

/-- The numerator at the protected low pole contains the factor
node(p−s)+s²=−p(p−2s), hence its fourth power gains four p-adic units. -/
theorem protected_low_numerator_depth (n p s : ℕ) [Fact p.Prime]
    (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) (hprotect : s ≤ n) :
    Apery.VG p ((Family.D n ^ 4).eval (Family.node (p-s))) 4 := by
  classical
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  have hord := ThirdBandGeometry.offset_order n p s h16 h8 hs
  have hsp : s ≤ p := by omega
  have h2sp : 2*s ≤ p := by omega
  have hs' : s ∈ Icc 1 n := Finset.mem_Icc.mpr ⟨hs1, hprotect⟩
  have hnode : Apery.VG p (Family.node (p-s)) 0 := by
    simpa using Phase5Tail.node_power_integral p (p-s) 1
  have hp1 : Apery.VG p (p : ℚ) 1 := by
    simpa only [zpow_one, Int.cast_one] using
      Apery.VG.primePow (p := p) (1 : ℤ)
  have hp2 : Apery.VG p (((p-2*s : ℕ) : ℚ)) 0 := Apery.VG.natCast _
  have hf : Apery.VG p (Family.node (p-s)+(s:ℚ)^2) 1 := by
    have he : Family.node (p-s)+(s:ℚ)^2 =
        -((p:ℚ)*(((p-2*s : ℕ) : ℚ))) := by
      simp only [Family.node, Nat.cast_sub hsp, Nat.cast_sub h2sp,
        Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [he]
    simpa only [add_zero] using (hp1.mul hp2).neg
  have hr : ∀ j ∈ (Icc 1 n).erase s,
      Apery.VG p (Family.node (p-s)+(j:ℚ)^2) 0 := by
    intro j hj
    have hj0 : Apery.VG p ((j:ℚ)^2) 0 := by
      simpa using (Apery.VG.natCast (p := p) j).pow 2
    exact hnode.add hj0
  have hrest : Apery.VG p
      (∏ j ∈ (Icc 1 n).erase s, (Family.node (p-s)+(j:ℚ)^2)) 0 := by
    simpa using (Apery.VG.prod (p := p) ((Icc 1 n).erase s)
      (r := fun _ => 0) hr)
  have hfactor : (Family.D n).eval (Family.node (p-s)) =
      (Family.node (p-s)+(s:ℚ)^2) *
        ∏ j ∈ (Icc 1 n).erase s, (Family.node (p-s)+(j:ℚ)^2) := by
    rw [NormMiddle.D_eq]
    simp only [Apery.D, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [← Finset.mul_prod_erase _ _ hs']
  have hD : Apery.VG p ((Family.D n).eval (Family.node (p-s))) 1 := by
    rw [hfactor]
    simpa only [add_zero] using hf.mul hrest
  simpa only [Polynomial.eval_pow, Nat.cast_ofNat, mul_one] using hD.pow 4

/-- Protected low residues have depth at least three, obtained from the
four-power numerator and the one-power denominator. -/
theorem protected_low_residue_depth (n p s : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) (hprotect : s ≤ n) :
    Apery.VG p (Family.residue n (p-s)) 3 := by
  have hnum := protected_low_numerator_depth n p s h16 h8 hs hprotect
  have hden : Middle.residueDen n (p-s) ≠ 0 := Middle.residueDen_ne_zero n (p-s)
  have hdenval := protected_low_residue_den_depth n p s hn h16 h8 hs hprotect
  have he : Family.residue n (p-s) =
      (Family.D n ^ 4).eval (Family.node (p-s)) / Middle.residueDen n (p-s) := by
    simp [Family.residue, Middle.residueDen]
  rw [he]
  by_cases hz : (Family.D n ^ 4).eval (Family.node (p-s)) = 0
  · simp [hz, Apery.VG]
  · right
    have hv : (4 : ℤ) ≤ padicValRat p ((Family.D n ^ 4).eval (Family.node (p-s))) := by
      exact_mod_cast (hnum.resolve_left hz)
    rw [padicValRat.div hz hden, hdenval]
    have hh : (3 : ℤ) ≤
        padicValRat p ((Family.D n ^ 4).eval (Family.node (p-s))) - 1 := by omega
    exact_mod_cast hh

/-- For a protected pair, the actual high-pole weight cost -2 is fully
cancelled by the depth-two collision minor. Only the low residue depth is
left as an explicit local input; no assumption on the high weight remains. -/
theorem protected_pair_minor_of_low_residue (n p s : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) (hprotect : s ≤ n)
    (r : ℚ) (hres : Apery.VG p (Family.residue n (p-s)) r)
    (i j k l : Fin (6*n)) (hij : i.val ≤ j.val) (hkl : k.val ≤ l.val) :
    Apery.GV p
      ((HighRankOne.poleMatrix n (p-s) + HighRankOne.poleMatrix n (p+s)) i k *
         (HighRankOne.poleMatrix n (p-s) + HighRankOne.poleMatrix n (p+s)) j l -
       (HighRankOne.poleMatrix n (p-s) + HighRankOne.poleMatrix n (p+s)) i l *
         (HighRankOne.poleMatrix n (p-s) + HighRankOne.poleMatrix n (p+s)) j k) r := by
  have hpoles := ThirdBandGeometry.offset_poles n p s h16 h8 hs
  have ha := Finset.mem_Icc.mp hpoles.2
  have hord := ThirdBandGeometry.offset_order n p s h16 h8 hs
  have hlowpole := CustomHigh.lowPole_integral n p (p-s) hn (by omega) (by omega) hord.2.2.1
  have hlow : Apery.GV p (HighRankOne.poleWeight n (p-s)) r := by
    simpa only [HighRankOne.poleWeight, add_zero] using Apery.GV.C_mul hres hlowpole
  have hhigh := protected_high_weight_depth n p s hn h16 h8 hs hprotect
  have hsum : (p-s)+(p+s) < p^2 :=
    Normalization.Profile.frozen_high_pole_sum_lt_square n p (p-s) (p+s)
      hn (by omega) ha.2 (Finset.mem_Icc.mp hpoles.1).2
  have hdiv : p ∣ (p-s)+(p+s) := by
    refine ⟨2, ?_⟩
    have ho := ThirdBandGeometry.offset_order n p s h16 h8 hs
    omega
  have hnode := HighMinorGain.node_depth_of_sum_collision p (p-s) (p+s) hsum hdiv
  have h := HighMinorGain.two_pole_matrix_minor_depth n p (p-s) (p+s)
    i j k l hij hkl hnode r (-2) hlow hhigh
  have he : r + (-2) + 2 = r := by ring
  rwa [he] at h

/-- Protected two-pole minors have depth at least three with no low-residue
hypothesis: all local ingredients are supplied by the preceding lemmas. -/
theorem protected_pair_minor_depth (n p s : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) (hprotect : s ≤ n)
    (i j k l : Fin (6*n)) (hij : i.val ≤ j.val) (hkl : k.val ≤ l.val) :
    Apery.GV p
      ((HighRankOne.poleMatrix n (p-s) + HighRankOne.poleMatrix n (p+s)) i k *
         (HighRankOne.poleMatrix n (p-s) + HighRankOne.poleMatrix n (p+s)) j l -
       (HighRankOne.poleMatrix n (p-s) + HighRankOne.poleMatrix n (p+s)) i l *
         (HighRankOne.poleMatrix n (p-s) + HighRankOne.poleMatrix n (p+s)) j k) 3 := by
  exact protected_pair_minor_of_low_residue n p s hn h16 h8 hs hprotect 3
    (protected_low_residue_depth n p s hn h16 h8 hs hprotect) i j k l hij hkl

end
end KTheta.ThirdActualMinor
