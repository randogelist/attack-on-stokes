import KTheta6N.Spine.KThetaThirdBandRegularizedDepth
import KTheta6N.Spine.KThetaHighMinorGain

/-! Candidate third-band lower-pole valuation bounds. No local Lean execution
or axiom audit has been performed. The determinant estimate remains open. -/

open Finset Polynomial
open scoped BigOperators
namespace KTheta.ThirdBandLowDepth
noncomputable section

/-- A retained lower complementary pole p-s has exactly the possible
collisions s and p+s in its third-band square class. -/
theorem low_node_charge (n p s b : ℕ)
    (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) (hb : b ∈ Family.poles n)
    (hne : p-s ≠ b) :
    Middle.nodeCharge p (p-s) b =
      (if b=s then (1 : ℤ) else 0) + (if b=p+s then 1 else 0) := by
  have hs' := Finset.mem_Icc.mp hs
  have hb' := Finset.mem_Icc.mp hb
  have hpoles := ThirdBandGeometry.offset_poles n p s h16 h8 hs
  have hord := ThirdBandGeometry.offset_order n p s h16 h8 hs
  have hdiff : ¬ (if p-s < b then b-(p-s) else p-s-b) = p := by
    split_ifs <;> omega
  have hsum : (p-s+b=p ∨ p-s+b=2*p ∨ p-s+b=3*p) ↔
      (b=s ∨ b=p+s) := by omega
  rw [HighCollisionArithmetic.nodeCharge_above_four n p (p-s) b
    (by omega) hpoles.2 hb hne]
  simp only [hdiff, if_false, zero_add, hsum]
  split_ifs <;> omega

/-- Exact denominator cost at p-s, including the extra low pole s when
the offset exceeds the protected range. -/
theorem low_residue_den_depth (n p s : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) :
    padicValRat p (Middle.residueDen n (p-s)) = if n<s then 2 else 1 := by
  classical
  have hpoles := ThirdBandGeometry.offset_poles n p s h16 h8 hs
  have hord := ThirdBandGeometry.offset_order n p s h16 h8 hs
  have hss : s ∈ (Family.poles n).erase (p-s) ↔ n<s := by
    constructor
    · intro h
      exact (ThirdBandGeometry.offset_mem_poles_iff n p s h16 h8 hs).mp
        (Finset.mem_erase.mp h).2
    · intro h
      exact Finset.mem_erase.mpr ⟨by omega,
        (ThirdBandGeometry.offset_mem_poles_iff n p s h16 h8 hs).mpr h⟩
  have hps : p+s ∈ (Family.poles n).erase (p-s) := by
    exact Finset.mem_erase.mpr ⟨by omega, hpoles.1⟩
  rw [Middle.residueDen_depth n p (p-s) hpoles.2
    (Normalization.Profile.frozen_high_square_separation n p hn (by omega))]
  unfold Middle.residueCharge
  calc
    (∑ b ∈ (Family.poles n).erase (p-s), Middle.nodeCharge p (p-s) b) =
        ∑ b ∈ (Family.poles n).erase (p-s),
          ((if b=s then (1 : ℤ) else 0) + (if b=p+s then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro b hb
      have hb' := Finset.mem_erase.mp hb
      exact low_node_charge n p s b h16 h8 hs hb'.2 (Ne.symm hb'.1)
    _ = if n<s then 2 else 1 := by
      rw [Finset.sum_add_distrib]
      by_cases h : n<s
      · have hmem := hss.mpr h
        simp [h, hmem, hps]
      · have hmem : s ∉ (Family.poles n).erase (p-s) := fun hs0 => h (hss.mp hs0)
        simp [h, hmem, hps]

/-- The low complementary residue costs at most two p-adic powers. -/
theorem low_residue_depth (n p s : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) :
    Apery.VG p (Family.residue n (p-s)) (-2) := by
  have hden : Middle.residueDen n (p-s) ≠ 0 := Middle.residueDen_ne_zero n (p-s)
  have hdenval := low_residue_den_depth n p s hn h16 h8 hs
  have hnum : Apery.VG p ((Family.D n ^ 4).eval (Family.node (p-s))) 0 :=
    Apery.VG.eval (Phase6Tail.numerator_gauss_integral p n)
      (by simpa using Phase5Tail.node_power_integral p (p-s) 1)
  have he : Family.residue n (p-s) =
      (Family.D n ^ 4).eval (Family.node (p-s)) / Middle.residueDen n (p-s) := by
    simp [Family.residue, Middle.residueDen]
  rw [he]
  by_cases hz : (Family.D n ^ 4).eval (Family.node (p-s)) = 0
  · simp [hz, Apery.VG]
  · right
    have hv : (0 : ℤ) ≤ padicValRat p ((Family.D n ^ 4).eval (Family.node (p-s))) := by
      exact_mod_cast (hnum.resolve_left hz)
    rw [padicValRat.div hz hden]
    have hh : (-2 : ℤ) ≤
        padicValRat p ((Family.D n ^ 4).eval (Family.node (p-s))) -
          padicValRat p (Middle.residueDen n (p-s)) := by
      split_ifs at hdenval <;> omega
    exact_mod_cast hh

/-- The actual low pole weight has depth at least minus two in every
third-band pair. -/
theorem low_pole_weight (n p s : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) :
    Apery.GV p (HighRankOne.poleWeight n (p-s)) (-2) := by
  have hord := ThirdBandGeometry.offset_order n p s h16 h8 hs
  have h := Apery.GV.C_mul
    (low_residue_depth n p s hn h16 h8 hs)
    (CustomHigh.lowPole_integral n p (p-s) hn (by omega) (by omega) (by omega))
  simpa only [HighRankOne.poleWeight, add_zero] using h

/-- A protected complementary low pole receives the same fourth-power
numerator gain as its high partner. -/
theorem protected_low_numerator_depth (n p s : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) (hprotect : s ≤ n) :
    Apery.VG p ((Family.D n ^ 4).eval (Family.node (p-s))) 4 := by
  classical
  have hs' := Finset.mem_Icc.mp hs
  have hord := ThirdBandGeometry.offset_order n p s h16 h8 hs
  have hsI : s ∈ Icc 1 n := Finset.mem_Icc.mpr ⟨hs'.1, hprotect⟩
  have hnode : Apery.VG p (Family.node (p-s)) 0 := by
    simpa using Phase5Tail.node_power_integral p (p-s) 1
  have hsum : s+(p-s) < p^2 := by
    have hlarge := Normalization.Profile.frozen_high_square_separation n p hn (by omega)
    omega
  have hdiv : p ∣ s+(p-s) := by
    have he : s+(p-s)=p := by omega
    rw [he]
  have hf : Apery.VG p (Family.node (p-s)+(s:ℚ)^2) 1 := by
    have h := HighMinorGain.node_depth_of_sum_collision p s (p-s) hsum hdiv
    simpa only [Family.node, sub_neg_eq_add] using h
  have hr : ∀ j ∈ (Icc 1 n).erase s,
      Apery.VG p (Family.node (p-s)+(j:ℚ)^2) 0 := by
    intro j hj
    have hj0 : Apery.VG p ((j:ℚ)^2) 0 := by
      simpa using (Apery.VG.natCast (p := p) j).pow 2
    exact hnode.add hj0
  have hrest : Apery.VG p
      (∏ j ∈ (Icc 1 n).erase s, (Family.node (p-s)+(j:ℚ)^2)) 0 := by
    simpa using (Apery.VG.prod (p := p) ((Icc 1 n).erase s) (r := fun _ => 0) hr)
  have hfactor : (Family.D n).eval (Family.node (p-s)) =
      (Family.node (p-s)+(s:ℚ)^2) *
        ∏ j ∈ (Icc 1 n).erase s, (Family.node (p-s)+(j:ℚ)^2) := by
    rw [NormMiddle.D_eq]
    simp only [Apery.D, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [← Finset.mul_prod_erase _ _ hsI]
  have hD : Apery.VG p ((Family.D n).eval (Family.node (p-s))) 1 := by
    rw [hfactor]
    simpa only [add_zero] using hf.mul hrest
  simpa only [Polynomial.eval_pow, Nat.cast_ofNat, mul_one] using hD.pow 4

/-- Protected low residue depth is at least three. -/
theorem protected_low_residue_depth (n p s : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) (hprotect : s ≤ n) :
    Apery.VG p (Family.residue n (p-s)) 3 := by
  have hnum := protected_low_numerator_depth n p s hn h16 h8 hs hprotect
  have hden : Middle.residueDen n (p-s) ≠ 0 := Middle.residueDen_ne_zero n (p-s)
  have hdenval := low_residue_den_depth n p s hn h16 h8 hs
  have hnlt : ¬ n < s := by omega
  simp only [if_neg hnlt] at hdenval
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

/-- The protected actual low pole weight has nonnegative integral gain 3. -/
theorem protected_low_pole_weight (n p s : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) (hprotect : s ≤ n) :
    Apery.GV p (HighRankOne.poleWeight n (p-s)) 3 := by
  have hord := ThirdBandGeometry.offset_order n p s h16 h8 hs
  have h := Apery.GV.C_mul
    (protected_low_residue_depth n p s hn h16 h8 hs hprotect)
    (CustomHigh.lowPole_integral n p (p-s) hn (by omega) (by omega) (by omega))
  simpa only [HighRankOne.poleWeight, add_zero] using h

end
end KTheta.ThirdBandLowDepth
