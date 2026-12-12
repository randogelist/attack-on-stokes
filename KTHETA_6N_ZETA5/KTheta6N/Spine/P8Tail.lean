import KTheta6N.Spine.P7Tail
import KTheta6N.Spine.P6Tail

/-!
Candidate assembly of the audited tail-residue and cofactor lemmas.
The cofactor, its unit bounds, and the two actual residue factorizations
remain explicit assumptions.  This is not the tail coefficient theorem.
-/

namespace KTheta.Phase8Tail

open Polynomial

noncomputable section

/-- For actual retained complementary poles in the tail range, the
individual residue-depth hypotheses are supplied by Phase 7.  Cofactor
factorization and unit hypotheses remain. -/
theorem complementary_residue_moment_pair_of_cofactor
    (n p a b k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 12*n < p)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (ha8 : a ≤ 8*n) (hb8 : b ≤ 8*n)
    (hab : a+b=p)
    (H : ℚ[X]) (hH : Apery.GV p H 0)
    (hne : Family.node a ≠ Family.node b)
    (hHa : H.eval (Family.node a) ≠ 0) (hHb : H.eval (Family.node b) ≠ 0)
    (hHai : Apery.VG p (H.eval (Family.node a))⁻¹ 0)
    (hHbi : Apery.VG p (H.eval (Family.node b))⁻¹ 0)
    (hfa : Family.residue n a = (Family.D n ^ 4).eval (Family.node a) /
      ((Family.node a-Family.node b) * H.eval (Family.node a)))
    (hfb : Family.residue n b = (Family.D n ^ 4).eval (Family.node b) /
      ((Family.node b-Family.node a) * H.eval (Family.node b))) :
    Apery.GV p
      (C (Family.residue n a * Family.node a ^ k) * Apery.poleValue a +
       C (Family.residue n b * Family.node b ^ k) * Apery.poleValue b) 0 := by
  have ha : a ∈ Family.poles n := Finset.mem_Icc.mpr ⟨by omega, ha8⟩
  have hb : b ∈ Family.poles n := Finset.mem_Icc.mpr ⟨by omega, hb8⟩
  apply Phase5Tail.complementary_residue_moment_pair n p a b k hn hp
    ha1 hb1 ha8 hb8 hab
    (Phase7Tail.residue_tail_depth n p a hn hp ha)
    (Phase7Tail.residue_tail_depth n p b hn hp hb)
  exact Phase6Tail.actual_residue_pair_sum_of_cofactor n p a b H hH hne
    hHa hHb hHai hHbi hfa hfb

end
end KTheta.Phase8Tail
