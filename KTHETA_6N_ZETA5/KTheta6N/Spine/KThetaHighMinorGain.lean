import KTheta6N.Spine.KThetaHighRankOne
import KTheta6N.Spine.KThetaThirdBandGeometry

/-!
Concrete p-adic Vandermonde gain for the actual retained-pole vectors.
These are uncompiled candidates for an external Lean build and audit. They
prove the paired two-node gain, not the full high-band determinant bound.
-/

open Polynomial Finset
namespace KTheta.HighMinorGain
noncomputable section

/-- Opposite signed residues force the corresponding actual nodes to agree
modulo p. The small-sum hypothesis is the one required by the audited node
valuation formula; equality of the pole indices is handled separately. -/
theorem node_depth_of_sum_collision (p a b : ℕ) [Fact p.Prime]
    (hs : a+b < p^2) (hdiv : p ∣ a+b) :
    Apery.VG p (Family.node b - Family.node a) 1 := by
  by_cases he : a = b
  · subst b
    simpa using (Apery.VG.zero (p := p) (1 : ℚ))
  · have hc : (1 : ℤ) ≤ Middle.nodeCharge p b a := by
      have hdiv' : p ∣ b+a := by simpa [Nat.add_comm] using hdiv
      unfold Middle.nodeCharge Middle.digit
      simp only [if_pos hdiv']
      split_ifs <;> norm_num
    have hv : (1 : ℚ) ≤
        (padicValRat p (Family.node b - Family.node a) : ℚ) := by
      rw [Middle.node_depth p (Ne.symm he) (by omega)]
      exact_mod_cast hc
    exact Or.inr hv

/-- Every power of two p-congruent actual nodes remains congruent modulo p. -/
theorem node_power_depth_of_collision (p a b k : ℕ) [Fact p.Prime]
    (hd : Apery.VG p (Family.node b - Family.node a) 1) :
    Apery.VG p (Family.node b ^ k - Family.node a ^ k) 1 := by
  have hb : Apery.VG p (Family.node b) 0 := by
    simpa using Phase5Tail.node_power_integral p b 1
  induction k with
  | zero => simpa using (Apery.VG.zero (p := p) (1 : ℚ))
  | succ k ih =>
      have ha := Phase5Tail.node_power_integral p a k
      have h1 : Apery.VG p ((Family.node b ^ k - Family.node a ^ k) *
          Family.node b) 1 := by simpa only [add_zero] using ih.mul hb
      have h2 : Apery.VG p (Family.node a ^ k *
          (Family.node b - Family.node a)) 1 := by
        simpa only [zero_add] using ha.mul hd
      have he : Family.node b ^ (k+1) - Family.node a ^ (k+1) =
          (Family.node b ^ k - Family.node a ^ k) * Family.node b +
            Family.node a ^ k * (Family.node b - Family.node a) := by
        simp only [pow_succ]
        ring
      rw [he]
      exact h1.add h2

/-- A two-node minor of the actual pole-vector matrix gains at least one
p-adic unit whenever the two square nodes collide. -/
theorem two_node_minor_depth (p a b : ℕ) [Fact p.Prime] {h : ℕ}
    (i j : Fin h) (hij : i.val ≤ j.val)
    (hd : Apery.VG p (Family.node b - Family.node a) 1) :
    Apery.GV p (HighRankOne.poleVector a i * HighRankOne.poleVector b j -
      HighRankOne.poleVector a j * HighRankOne.poleVector b i) 1 := by
  rw [HighRankOne.two_node_minor_factor a b i j hij]
  have ha := Phase5Tail.node_power_integral p a i.val
  have hb := Phase5Tail.node_power_integral p b i.val
  have hf : Apery.VG p (Family.node a ^ i.val * Family.node b ^ i.val) 0 := by
    simpa only [zero_add] using ha.mul hb
  have hd' : Apery.GV p (C (Family.node b ^ (j.val-i.val)) -
      C (Family.node a ^ (j.val-i.val))) 1 := by
    simpa only [← Polynomial.C_sub] using
      (Apery.GV.C (node_power_depth_of_collision p a b (j.val-i.val) hd))
  simpa only [zero_add] using (Apery.GV.C_mul hf hd')

/-- The paired row and column minors provide the depth-two Vandermonde gain. -/
theorem two_minor_product_depth (p a b : ℕ) [Fact p.Prime] {h : ℕ}
    (i j k l : Fin h) (hij : i.val ≤ j.val) (hkl : k.val ≤ l.val)
    (hd : Apery.VG p (Family.node b - Family.node a) 1) :
    Apery.GV p
      ((HighRankOne.poleVector a i * HighRankOne.poleVector b j -
        HighRankOne.poleVector a j * HighRankOne.poleVector b i) *
       (HighRankOne.poleVector a k * HighRankOne.poleVector b l -
        HighRankOne.poleVector a l * HighRankOne.poleVector b k)) 2 := by
  have h1 := two_node_minor_depth p a b i j hij hd
  have h2 := two_node_minor_depth p a b k l hkl hd
  have hprod := h1.mul h2
  have hdepth : (1 : ℚ) + 1 = 2 := by norm_num
  rw [hdepth] at hprod
  exact hprod

/-- The two actual retained poles p−s and p+s in a third-band cluster have
colliding nodes and therefore give the paired depth-two minor gain. -/
theorem third_band_pair_minor_product_depth (n p s : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) {h : ℕ}
    (i j k l : Fin h) (hij : i.val ≤ j.val) (hkl : k.val ≤ l.val) :
    Apery.GV p
      ((HighRankOne.poleVector (p-s) i * HighRankOne.poleVector (p+s) j -
        HighRankOne.poleVector (p-s) j * HighRankOne.poleVector (p+s) i) *
       (HighRankOne.poleVector (p-s) k * HighRankOne.poleVector (p+s) l -
        HighRankOne.poleVector (p-s) l * HighRankOne.poleVector (p+s) k)) 2 := by
  have hpair := ThirdBandGeometry.offset_poles n p s h16 h8 hs
  have ha := Finset.mem_Icc.mp hpair.2
  have hb := Finset.mem_Icc.mp hpair.1
  have hp3 : 3*n < p := by omega
  have hsum : (p-s)+(p+s) < p^2 :=
    Normalization.Profile.frozen_high_pole_sum_lt_square n p (p-s) (p+s)
      hn hp3 ha.2 hb.2
  have hs' := Finset.mem_Icc.mp hs
  have hord := ThirdBandGeometry.offset_order n p s h16 h8 hs
  have hdiv : p ∣ (p-s)+(p+s) := by
    refine ⟨2, ?_⟩
    omega
  exact two_minor_product_depth p (p-s) (p+s) i j k l hij hkl
    (node_depth_of_sum_collision p (p-s) (p+s) hsum hdiv)

/-- Exact two-pole contribution to an arbitrary two-by-two minor of the
actual pole matrix. This identity exposes the row and column Vandermonde
factors; it does not involve the quotient matrix. -/
theorem two_pole_matrix_minor_factor (n a b : ℕ) (i j k l : Fin (6*n)) :
    (HighRankOne.poleMatrix n a + HighRankOne.poleMatrix n b) i k *
      (HighRankOne.poleMatrix n a + HighRankOne.poleMatrix n b) j l -
    (HighRankOne.poleMatrix n a + HighRankOne.poleMatrix n b) i l *
      (HighRankOne.poleMatrix n a + HighRankOne.poleMatrix n b) j k =
    (HighRankOne.poleWeight n a * HighRankOne.poleWeight n b) *
      ((HighRankOne.poleVector a i * HighRankOne.poleVector b j -
        HighRankOne.poleVector a j * HighRankOne.poleVector b i) *
       (HighRankOne.poleVector a k * HighRankOne.poleVector b l -
        HighRankOne.poleVector a l * HighRankOne.poleVector b k)) := by
  simp only [Matrix.add_apply, HighRankOne.poleMatrix, Matrix.of_apply]
  ring

/-- The actual two-pole matrix minor acquires the paired depth-two gain
above any separately established depths of its two pole weights. -/
theorem two_pole_matrix_minor_depth (n p a b : ℕ) [Fact p.Prime]
    (i j k l : Fin (6*n)) (hij : i.val ≤ j.val) (hkl : k.val ≤ l.val)
    (hd : Apery.VG p (Family.node b - Family.node a) 1)
    (ra rb : ℚ)
    (ha : Apery.GV p (HighRankOne.poleWeight n a) ra)
    (hb : Apery.GV p (HighRankOne.poleWeight n b) rb) :
    Apery.GV p
      ((HighRankOne.poleMatrix n a + HighRankOne.poleMatrix n b) i k *
         (HighRankOne.poleMatrix n a + HighRankOne.poleMatrix n b) j l -
       (HighRankOne.poleMatrix n a + HighRankOne.poleMatrix n b) i l *
         (HighRankOne.poleMatrix n a + HighRankOne.poleMatrix n b) j k)
      (ra + rb + 2) := by
  rw [two_pole_matrix_minor_factor]
  exact (ha.mul hb).mul (two_minor_product_depth p a b i j k l hij hkl hd)

end
end KTheta.HighMinorGain
