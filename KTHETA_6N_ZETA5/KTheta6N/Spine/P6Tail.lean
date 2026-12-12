import KTheta6N.Spine.P5Tail
import KTheta6N.Spine.Apery_Arith_IntPoly

/-!
Candidate polynomial divided-difference and paired-residue lemmas for the
tail coefficient input. These proof bodies have not been run through Lean.
The unit bounds and the identification of actual residue denominators are
explicit hypotheses; the tail coefficient estimate is not established.
-/

namespace KTheta.Phase6Tail

open Polynomial

noncomputable section

/-- Each frozen numerator factor and hence the actual polynomial D has
p-integral coefficients, with no prime-band restriction. -/
theorem D_gauss_integral (p n : ℕ) [Fact p.Prime] :
    Apery.GV p (Family.D n) 0 := by
  have hprod := Apery.GV.prod (p := p) (Finset.Icc 1 n)
    (f := fun a : ℕ => (X : ℚ[X]) + C ((a : ℚ)^2))
    (r := fun _ : ℕ => (0 : ℚ)) (by
      intro a ha
      have hc : Apery.VG p ((a : ℚ)^2) 0 := by
        simpa using (Apery.VG.natCast (p := p) a).pow 2
      exact Apery.GV.X.add (Apery.GV.C hc))
  simpa only [Family.D, Finset.sum_const_zero] using hprod

/-- The numerator D^4 used by the reduced residue formula is p-integral. -/
theorem numerator_gauss_integral (p n : ℕ) [Fact p.Prime] :
    Apery.GV p (Family.D n ^ 4) 0 := by
  simpa using (D_gauss_integral p n).pow 4

/-- Dividing the difference of two evaluations of a p-integral polynomial
by the difference of the points is again p-integral. -/
theorem divided_difference_integral (p : ℕ) [Fact p.Prime]
    (Q : ℚ[X]) (u v : ℚ) (hQ : Apery.GV p Q 0)
    (hu : Apery.VG p u 0) (hv : Apery.VG p v 0) (huv : u ≠ v) :
    Apery.VG p ((Q.eval u - Q.eval v) / (u-v)) 0 := by
  let F : ℚ[X] := Q - C (Q.eval v)
  have hF : Apery.GV p F 0 := by
    exact hQ.sub (Apery.GV.C (Apery.VG.eval hQ hv))
  have hz : F.IsRoot v := by
    simp [F, Polynomial.IsRoot]
  have hfac : F = (X - C v) * (F /ₘ (X - C v)) :=
    ((mul_divByMonic_eq_iff_isRoot).mpr hz).symm
  have hquot : Apery.GV p (F /ₘ (X - C v)) 0 :=
    Apery.GV.divByMonic_X_sub_C hF hv
  have hval := Apery.VG.eval hquot hu
  have heval := congrArg (fun P : ℚ[X] => P.eval u) hfac
  simp only [F, eval_sub, eval_C, eval_mul, eval_X] at heval
  have heq : (Q.eval u - Q.eval v) / (u-v) =
      (F /ₘ (X - C v)).eval u := by
    apply (div_eq_iff (sub_ne_zero.mpr huv)).2
    simpa only [mul_comm] using heval
  rw [heq]
  exact hval

/-- Two residues with a shared complementary factor have integral sum when
the remaining denominator factors are p-units. This theorem supplies the
divided-difference step; applying it to concrete family residues still needs
the denominator factorization and p-unit hypotheses. -/
theorem paired_divided_residues_integral (p : ℕ) [Fact p.Prime]
    (Q H : ℚ[X]) (u v : ℚ)
    (hQ : Apery.GV p Q 0) (hH : Apery.GV p H 0)
    (hu : Apery.VG p u 0) (hv : Apery.VG p v 0) (huv : u ≠ v)
    (huH : H.eval u ≠ 0) (hvH : H.eval v ≠ 0)
    (huInv : Apery.VG p (H.eval u)⁻¹ 0)
    (hvInv : Apery.VG p (H.eval v)⁻¹ 0) :
    Apery.VG p
      (Q.eval u / ((u-v)*H.eval u) + Q.eval v / ((v-u)*H.eval v)) 0 := by
  have hQdiff := divided_difference_integral p Q u v hQ hu hv huv
  have hHdiff := divided_difference_integral p H u v hH hu hv huv
  have hQv := Apery.VG.eval hQ hv
  have hleft : Apery.VG p
      (((Q.eval u - Q.eval v) / (u-v)) * (H.eval u)⁻¹) 0 := by
    simpa using hQdiff.mul huInv
  have hright : Apery.VG p
      (Q.eval v * ((H.eval u - H.eval v) / (u-v)) *
        (H.eval u)⁻¹ * (H.eval v)⁻¹) 0 := by
    simpa using ((hQv.mul hHdiff).mul huInv).mul hvInv
  have he : Q.eval u / ((u-v)*H.eval u) + Q.eval v / ((v-u)*H.eval v) =
      ((Q.eval u - Q.eval v) / (u-v)) * (H.eval u)⁻¹ -
        Q.eval v * ((H.eval u - H.eval v) / (u-v)) *
          (H.eval u)⁻¹ * (H.eval v)⁻¹ := by
    have huv' : u-v ≠ 0 := sub_ne_zero.mpr huv
    have hvu' : v-u ≠ 0 := sub_ne_zero.mpr huv.symm
    field_simp [huH, hvH, huv', hvu'] <;> ring
  rw [he]
  exact hleft.sub hright

/-- Specialization to the actual frozen residue weights, given explicit
factorizations of their denominators and p-unit bounds for the cofactors. -/
theorem actual_residue_pair_sum_of_factorization
    (n p a b : ℕ) [Fact p.Prime]
    (Q H : ℚ[X]) (hQ : Apery.GV p Q 0) (hH : Apery.GV p H 0)
    (hne : Family.node a ≠ Family.node b)
    (hHa : H.eval (Family.node a) ≠ 0) (hHb : H.eval (Family.node b) ≠ 0)
    (hHai : Apery.VG p (H.eval (Family.node a))⁻¹ 0)
    (hHbi : Apery.VG p (H.eval (Family.node b))⁻¹ 0)
    (ha : Family.residue n a = Q.eval (Family.node a) /
      ((Family.node a-Family.node b) * H.eval (Family.node a)))
    (hb : Family.residue n b = Q.eval (Family.node b) /
      ((Family.node b-Family.node a) * H.eval (Family.node b))) :
    Apery.VG p (Family.residue n a + Family.residue n b) 0 := by
  rw [ha, hb]
  apply paired_divided_residues_integral p Q H (Family.node a) (Family.node b)
    hQ hH ?_ ?_ hne hHa hHb hHai hHbi
  · simpa using Phase5Tail.node_power_integral p a 1
  · simpa using Phase5Tail.node_power_integral p b 1

/-- The same result for the actual frozen numerator D^4; no hypothesis
about numerator integrality is required. -/
theorem actual_residue_pair_sum_of_cofactor
    (n p a b : ℕ) [Fact p.Prime]
    (H : ℚ[X]) (hH : Apery.GV p H 0)
    (hne : Family.node a ≠ Family.node b)
    (hHa : H.eval (Family.node a) ≠ 0) (hHb : H.eval (Family.node b) ≠ 0)
    (hHai : Apery.VG p (H.eval (Family.node a))⁻¹ 0)
    (hHbi : Apery.VG p (H.eval (Family.node b))⁻¹ 0)
    (ha : Family.residue n a = (Family.D n ^ 4).eval (Family.node a) /
      ((Family.node a-Family.node b) * H.eval (Family.node a)))
    (hb : Family.residue n b = (Family.D n ^ 4).eval (Family.node b) /
      ((Family.node b-Family.node a) * H.eval (Family.node b))) :
    Apery.VG p (Family.residue n a + Family.residue n b) 0 :=
  actual_residue_pair_sum_of_factorization n p a b (Family.D n ^ 4) H
    (numerator_gauss_integral p n) hH hne hHa hHb hHai hHbi ha hb

/-- The factorization hypotheses discharge the residue-sum input of the
audited complementary moment-pair lemma. Individual residue depth and
cofactor-unit estimates are still explicit. -/
theorem complementary_residue_moment_pair_of_factorization
    (n p a b k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 12*n < p)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (ha8 : a ≤ 8*n) (hb8 : b ≤ 8*n)
    (hab : a+b=p)
    (Q H : ℚ[X]) (hQ : Apery.GV p Q 0) (hH : Apery.GV p H 0)
    (hne : Family.node a ≠ Family.node b)
    (hHa : H.eval (Family.node a) ≠ 0) (hHb : H.eval (Family.node b) ≠ 0)
    (hHai : Apery.VG p (H.eval (Family.node a))⁻¹ 0)
    (hHbi : Apery.VG p (H.eval (Family.node b))⁻¹ 0)
    (ha : Family.residue n a = Q.eval (Family.node a) /
      ((Family.node a-Family.node b) * H.eval (Family.node a)))
    (hb : Family.residue n b = Q.eval (Family.node b) /
      ((Family.node b-Family.node a) * H.eval (Family.node b)))
    (hra : Apery.VG p (Family.residue n a) (-1))
    (hrb : Apery.VG p (Family.residue n b) (-1)) :
    Apery.GV p
      (C (Family.residue n a * Family.node a ^ k) * Apery.poleValue a +
       C (Family.residue n b * Family.node b ^ k) * Apery.poleValue b) 0 := by
  apply Phase5Tail.complementary_residue_moment_pair n p a b k hn hp
    ha1 hb1 ha8 hb8 hab hra hrb
  exact actual_residue_pair_sum_of_factorization n p a b Q H hQ hH hne
    hHa hHb hHai hHbi ha hb

end
end KTheta.Phase6Tail
