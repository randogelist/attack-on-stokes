import KTheta6N.Spine.P4Harmonic
import KTheta6N.Spine.P3Tail

/-!
Candidate tail residue-pair algebra for external native Lean.  No Lean run or
axiom audit has been performed on this file.  It reduces integrality of a
paired pole contribution to explicit residue estimates; it does not prove
those estimates, the polynomial-part estimate, or the tail coefficient input.
-/

namespace KTheta.Phase5Tail

open Polynomial

noncomputable section

/-- A scalar p-integral node raised to any natural power remains p-integral. -/
theorem node_power_integral (p a k : ℕ) [Fact p.Prime] :
    Apery.VG p (Family.node a ^ k) 0 := by
  have ha : Apery.VG p ((a : ℚ)^2) 0 := by
    simpa using (Apery.VG.natCast (p := p) a).pow 2
  have hn : Apery.VG p (Family.node a) 0 := by
    simpa only [Family.node] using ha.neg
  simpa using hn.pow k

/-- Complementary node values differ by a p-divisible rational integer. -/
theorem complementary_node_depth (p a b : ℕ) [Fact p.Prime]
    (hab : a + b = p) :
    Apery.VG p (Family.node b - Family.node a) 1 := by
  have hsum : (a : ℚ) + (b : ℚ) = (p : ℚ) := by exact_mod_cast hab
  have hp : Apery.VG p ((a : ℚ) + (b : ℚ)) 1 := by
    rw [hsum]
    simpa only [zpow_one, Int.cast_one] using Apery.VG.primePow (p := p) (1 : ℤ)
  have hdiff : Apery.VG p ((a : ℚ) - (b : ℚ)) 0 :=
    (Apery.VG.natCast (p := p) a).sub (Apery.VG.natCast (p := p) b)
  have he : Family.node b - Family.node a =
      ((a : ℚ) - (b : ℚ)) * ((a : ℚ) + (b : ℚ)) := by
    simp only [Family.node]
    ring
  rw [he]
  simpa only [zero_add] using hdiff.mul hp

/-- All powers of complementary node values have the same residue modulo p. -/
theorem complementary_node_power_depth (p a b k : ℕ) [Fact p.Prime]
    (hab : a + b = p) :
    Apery.VG p (Family.node b ^ k - Family.node a ^ k) 1 := by
  have hd := complementary_node_depth p a b hab
  have hb : Apery.VG p (Family.node b) 0 := by
    simpa using node_power_integral p b 1
  induction k with
  | zero =>
      simpa using (Apery.VG.zero (p := p) (1 : ℚ))
  | succ k ih =>
      have ha := node_power_integral p a k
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

/-- One residue-pair sum bound propagates to every polynomial moment. -/
theorem residue_weight_sum_integral (n p a b k : ℕ) [Fact p.Prime]
    (hab : a+b=p)
    (hb : Apery.VG p (Family.residue n b) (-1))
    (hsum : Apery.VG p (Family.residue n a + Family.residue n b) 0) :
    Apery.VG p (Family.residue n a * Family.node a ^ k +
      Family.residue n b * Family.node b ^ k) 0 := by
  have h1 : Apery.VG p ((Family.residue n a + Family.residue n b) *
      Family.node a ^ k) 0 := by
    simpa using hsum.mul (node_power_integral p a k)
  have h2 : Apery.VG p (Family.residue n b *
      (Family.node b ^ k - Family.node a ^ k)) 0 := by
    have h := hb.mul (complementary_node_power_depth p a b k hab)
    have hz : (-1 : ℚ) + 1 = 0 := by norm_num
    rw [hz] at h
    exact h
  have he : Family.residue n a * Family.node a ^ k +
      Family.residue n b * Family.node b ^ k =
      (Family.residue n a + Family.residue n b) * Family.node a ^ k +
        Family.residue n b * (Family.node b ^ k - Family.node a ^ k) := by ring
  rw [he]
  exact h1.add h2

/-- If two p-integral pole polynomials agree mod p, one pair of scalar
weights at depth -1 is harmless once their sum is p-integral. -/
theorem weighted_pair_integral (p : ℕ) [Fact p.Prime]
    (A B : ℚ[X]) (r s : ℚ)
    (hA : Apery.GV p (A-B) 1) (hB : Apery.GV p B 0)
    (hr : Apery.VG p r (-1)) (hrs : Apery.VG p (r+s) 0) :
    Apery.GV p (C r * A + C s * B) 0 := by
  have h1 : Apery.GV p (C r * (A-B)) 0 := by
    have h := Apery.GV.C_mul hr hA
    have hz : (-1 : ℚ) + 1 = 0 := by norm_num
    rw [hz] at h
    exact h
  have h2 : Apery.GV p (C (r+s) * B) 0 := by
    simpa using Apery.GV.C_mul hrs hB
  have he : C r * A + C s * B = C r * (A-B) + C (r+s) * B := by
    simp only [Polynomial.C_add]
    ring
  rw [he]
  exact h1.add h2

/-- Actual complementary tail poles cancel after the two explicit residue
estimates are supplied. The estimates remain unproved hypotheses. -/
theorem complementary_residue_moment_pair (n p a b k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 12*n < p)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ha8 : a ≤ 8*n) (hb8 : b ≤ 8*n)
    (hab : a+b=p)
    (hra : Apery.VG p (Family.residue n a) (-1))
    (hrb : Apery.VG p (Family.residue n b) (-1))
    (hsum : Apery.VG p (Family.residue n a + Family.residue n b) 0) :
    Apery.GV p
      (C (Family.residue n a * Family.node a ^ k) * Apery.poleValue a +
       C (Family.residue n b * Family.node b ^ k) * Apery.poleValue b) 0 := by
  apply weighted_pair_integral p (Apery.poleValue a) (Apery.poleValue b)
    (Family.residue n a * Family.node a ^ k)
    (Family.residue n b * Family.node b ^ k)
  · exact Phase4Harmonic.poleValue_pair_depth n p a b hn (by omega) ha hb
      (by omega) (by omega) hab
  · exact P3Tail.pole_value_integral n p b hn hp hb hb8
  · simpa using hra.mul (node_power_integral p a k)
  · exact residue_weight_sum_integral n p a b k hab hrb hsum

end
end KTheta.Phase5Tail
