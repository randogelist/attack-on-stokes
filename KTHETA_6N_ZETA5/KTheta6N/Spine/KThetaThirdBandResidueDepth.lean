import KTheta6N.Spine.KThetaThirdBandClusters
import KTheta6N.Spine.KThetaHighCollisionArithmetic
import KTheta6N.Spine.KThetaHighPairs

/-!
Exact residue-denominator cost for a high pole in the third prime band.
Candidate proof bodies for external Lean 4.33.0. These lemmas do not prove
ThirdBand or the full high-coefficient input; no local Lean run was made.
-/

open Finset Polynomial
open scoped BigOperators
namespace KTheta.ThirdBandResidueDepth
noncomputable section

/-- The two potential collisions of the actual high pole p+s are the
retained complementary pole p-s and the offset s, when it is retained. -/
theorem high_node_charge (n p s b : ℕ)
    (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) (hb : b ∈ Family.poles n)
    (hne : p+s ≠ b) :
    Middle.nodeCharge p (p+s) b =
      (if b=s then (1 : ℤ) else 0) + (if b=p-s then 1 else 0) := by
  have hs' := Finset.mem_Icc.mp hs
  have hb' := Finset.mem_Icc.mp hb
  have hpoles := ThirdBandGeometry.offset_poles n p s h16 h8 hs
  have hord := ThirdBandGeometry.offset_order n p s h16 h8 hs
  have hdiff : (if p+s < b then b-(p+s) else p+s-b) = p ↔ b=s := by
    split_ifs <;> omega
  have hsum : (p+s+b=p ∨ p+s+b=2*p ∨ p+s+b=3*p) ↔ b=p-s := by omega
  rw [HighCollisionArithmetic.nodeCharge_above_four n p (p+s) b
    (by omega) hpoles.1 hb hne]
  simp only [hdiff, hsum]

/-- The exact denominator valuation at each actual high pole: one unit of
cost for a protected offset, and two when the offset itself is retained. -/
theorem high_residue_den_depth (n p s : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) :
    padicValRat p (Middle.residueDen n (p+s)) = if n<s then 2 else 1 := by
  classical
  have hpoles := ThirdBandGeometry.offset_poles n p s h16 h8 hs
  have hs' := Finset.mem_Icc.mp hs
  have hord := ThirdBandGeometry.offset_order n p s h16 h8 hs
  have hss : s ∈ (Family.poles n).erase (p+s) ↔ n<s := by
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    have hne : s ≠ p+s := by omega
    constructor
    · intro hmem
      exact (ThirdBandGeometry.offset_mem_poles_iff n p s h16 h8 hs).mp
        (Finset.mem_erase.mp hmem).2
    · intro hmem
      exact Finset.mem_erase.mpr ⟨hne,
        (ThirdBandGeometry.offset_mem_poles_iff n p s h16 h8 hs).mpr hmem⟩
  have hps : p-s ∈ (Family.poles n).erase (p+s) := by
    apply Finset.mem_erase.mpr
    exact ⟨by omega, hpoles.2⟩
  rw [Middle.residueDen_depth n p (p+s) hpoles.1
    (Normalization.Profile.frozen_high_square_separation n p hn (by omega))]
  unfold Middle.residueCharge
  calc
    (∑ b ∈ (Family.poles n).erase (p+s), Middle.nodeCharge p (p+s) b) =
        ∑ b ∈ (Family.poles n).erase (p+s),
          ((if b=s then (1 : ℤ) else 0) + (if b=p-s then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro b hb
      have hb' := Finset.mem_erase.mp hb
      exact high_node_charge n p s b h16 h8 hs hb'.2 (Ne.symm hb'.1)
    _ = if n<s then 2 else 1 := by
      rw [Finset.sum_add_distrib]
      by_cases h : n<s
      · have hmem := hss.mpr h
        simp [h, hmem, hps]
      · have hmem : s ∉ (Family.poles n).erase (p+s) := fun hs0 => h (hss.mp hs0)
        simp [h, hmem, hps]

/-- Every retained pole above p in the third band has denominator cost at
most two. This is an actual p-adic denominator statement, not a budget
assumption. -/
theorem high_residue_den_le_two (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (ha : a ∈ Family.poles n) (hpa : p<a) :
    padicValRat p (Middle.residueDen n a) ≤ 2 := by
  obtain ⟨s, ⟨hs, he⟩, _⟩ := ThirdBandGeometry.high_pole_unique_offset n p a ha hpa
  rw [he, high_residue_den_depth n p s hn h16 h8 hs]
  split_ifs <;> omega

/-- The actual rational residue of a high pole has p-adic depth at least -2.
The stronger protected-offset numerator gain is a separate statement. -/
theorem high_residue_depth (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (ha : a ∈ Family.poles n) (hpa : p<a) :
    Apery.VG p (Family.residue n a) (-2) := by
  have hden : Middle.residueDen n a ≠ 0 := Middle.residueDen_ne_zero n a
  have hdenval := high_residue_den_le_two n p a hn h16 h8 ha hpa
  have hnum : Apery.VG p ((Family.D n ^ 4).eval (Family.node a)) 0 :=
    Apery.VG.eval (Phase6Tail.numerator_gauss_integral p n)
      (by simpa using Phase5Tail.node_power_integral p a 1)
  have he : Family.residue n a =
      (Family.D n ^ 4).eval (Family.node a) / Middle.residueDen n a := by
    simp [Family.residue, Middle.residueDen]
  rw [he]
  by_cases hz : (Family.D n ^ 4).eval (Family.node a) = 0
  · simp [hz, Apery.VG]
  · right
    have hv : (0 : ℤ) ≤ padicValRat p ((Family.D n ^ 4).eval (Family.node a)) := by
      exact_mod_cast (hnum.resolve_left hz)
    rw [padicValRat.div hz hden]
    have hh : (-2 : ℤ) ≤
        padicValRat p ((Family.D n ^ 4).eval (Family.node a)) -
          padicValRat p (Middle.residueDen n a) := by omega
    exact_mod_cast hh


/-- At a protected offset, one concrete numerator factor is divisible by p.
The other numerator factors are p-integral. -/
theorem protected_numerator_depth (n p s : ℕ) [Fact p.Prime]
    (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    Apery.VG p ((Family.D n ^ 4).eval (Family.node (p+s))) 4 := by
  classical
  have hs : s ∈ Icc 1 n := Finset.mem_Icc.mpr ⟨hs1, hsn⟩
  have hnode : Apery.VG p (Family.node (p+s)) 0 := by
    simpa using Phase5Tail.node_power_integral p (p+s) 1
  have hp1 : Apery.VG p (p : ℚ) 1 := by
    simpa only [zpow_one, Int.cast_one] using
      Apery.VG.primePow (p := p) (1 : ℤ)
  have hp2 : Apery.VG p (((p+2*s : ℕ) : ℚ)) 0 := Apery.VG.natCast _
  have hf : Apery.VG p (Family.node (p+s)+(s:ℚ)^2) 1 := by
    have he : Family.node (p+s)+(s:ℚ)^2 =
        -((p:ℚ)*(((p+2*s : ℕ) : ℚ))) := by
      simp only [Family.node, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [he]
    simpa only [add_zero] using (hp1.mul hp2).neg
  have hr : ∀ j ∈ (Icc 1 n).erase s,
      Apery.VG p (Family.node (p+s)+(j:ℚ)^2) 0 := by
    intro j hj
    have hj0 : Apery.VG p ((j:ℚ)^2) 0 := by
      simpa using (Apery.VG.natCast (p := p) j).pow 2
    exact hnode.add hj0
  have hrest : Apery.VG p
      (∏ j ∈ (Icc 1 n).erase s, (Family.node (p+s)+(j:ℚ)^2)) 0 := by
    simpa using (Apery.VG.prod (p := p) ((Icc 1 n).erase s)
      (r := fun _ => 0) hr)
  have hfactor : (Family.D n).eval (Family.node (p+s)) =
      (Family.node (p+s)+(s:ℚ)^2) *
        ∏ j ∈ (Icc 1 n).erase s, (Family.node (p+s)+(j:ℚ)^2) := by
    rw [NormMiddle.D_eq]
    simp only [Apery.D, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [← Finset.mul_prod_erase _ _ hs]
  have hD : Apery.VG p ((Family.D n).eval (Family.node (p+s))) 1 := by
    rw [hfactor]
    simpa only [add_zero] using hf.mul hrest
  simpa only [Polynomial.eval_pow, Nat.cast_ofNat, mul_one] using hD.pow 4

/-- Protected high-pole residues gain four numerator powers against the
one-power denominator collision, yielding depth at least three. -/
theorem protected_high_residue_depth (n p s : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) (hprotect : s ≤ n) :
    Apery.VG p (Family.residue n (p+s)) 3 := by
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  have hnum := protected_numerator_depth n p s hs1 hprotect
  have hden : Middle.residueDen n (p+s) ≠ 0 := Middle.residueDen_ne_zero n (p+s)
  have hdenval := high_residue_den_depth n p s hn h16 h8 hs
  have hnlt : ¬ n < s := by omega
  simp only [if_neg hnlt] at hdenval
  have he : Family.residue n (p+s) =
      (Family.D n ^ 4).eval (Family.node (p+s)) / Middle.residueDen n (p+s) := by
    simp [Family.residue, Middle.residueDen]
  rw [he]
  by_cases hz : (Family.D n ^ 4).eval (Family.node (p+s)) = 0
  · simp [hz, Apery.VG]
  · right
    have hv : (4 : ℤ) ≤ padicValRat p ((Family.D n ^ 4).eval (Family.node (p+s))) := by
      exact_mod_cast (hnum.resolve_left hz)
    rw [padicValRat.div hz hden, hdenval]
    have hh : (3 : ℤ) ≤
        padicValRat p ((Family.D n ^ 4).eval (Family.node (p+s))) - 1 := by omega
    exact_mod_cast hh

end
end KTheta.ThirdBandResidueDepth
