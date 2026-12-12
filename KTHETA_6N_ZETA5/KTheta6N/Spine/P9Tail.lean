import KTheta6N.Spine.P8Tail

/-!
Concrete complementary-pole cofactor and local unit reductions. These are
Lean proof candidates: no local Lean build has been run. Global pairing and
the polynomial-part tail coefficient bounds remain separate obligations.
-/

namespace KTheta.Phase9Tail

open Polynomial Finset
open scoped BigOperators
noncomputable section

/-- Delete both complementary indices from the frozen denominator. -/
def cofactor (n a b : ℕ) : ℚ[X] :=
  ∏ c ∈ ((Family.poles n).erase a).erase b,
    ((X : ℚ[X]) - C (Family.node c))

/-- The concrete cofactor is p-integral for every prime p. -/
theorem cofactor_gauss (p n a b : ℕ) [Fact p.Prime] :
    Apery.GV p (cofactor n a b) 0 := by
  have h := Apery.GV.prod (p := p) (((Family.poles n).erase a).erase b)
    (f := fun c : ℕ => (X : ℚ[X]) - C (Family.node c))
    (r := fun _ : ℕ => (0 : ℚ)) (by
      intro c hc
      have hc0 : Apery.VG p (Family.node c) 0 := by
        simpa using Phase5Tail.node_power_integral p c 1
      exact Apery.GV.X.sub (Apery.GV.C hc0))
  simpa only [cofactor, Finset.sum_const_zero] using h

/-- The denominator at a splits off the b-factor and evaluates the same
cofactor polynomial. -/
theorem residueDen_split_left (n a b : ℕ)
    (hb : b ∈ Family.poles n) (hne : a ≠ b) :
    Middle.residueDen n a =
      (Family.node a - Family.node b) * (cofactor n a b).eval (Family.node a) := by
  classical
  have hb' : b ∈ (Family.poles n).erase a := Finset.mem_erase.mpr ⟨Ne.symm hne, hb⟩
  unfold Middle.residueDen cofactor
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact (Finset.mul_prod_erase ((Family.poles n).erase a)
    (fun c => Family.node a - Family.node c) hb').symm

/-- At b the same cofactor appears, with the complementary factor reversed. -/
theorem residueDen_split_right (n a b : ℕ)
    (ha : a ∈ Family.poles n) (hne : a ≠ b) :
    Middle.residueDen n b =
      (Family.node b - Family.node a) * (cofactor n a b).eval (Family.node b) := by
  classical
  have ha' : a ∈ (Family.poles n).erase b := Finset.mem_erase.mpr ⟨hne, ha⟩
  unfold Middle.residueDen cofactor
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have herase : ((Family.poles n).erase a).erase b =
      ((Family.poles n).erase b).erase a := by
    ext x
    simp only [Finset.mem_erase]
    tauto
  rw [herase]
  exact (Finset.mul_prod_erase ((Family.poles n).erase b)
    (fun c => Family.node b - Family.node c) ha').symm

/-- A non-complementary pair of positive indices below p has a p-unit
node difference. -/
theorem node_difference_unit (p a c : ℕ) [Fact p.Prime]
    (ha : 0 < a) (hc : 0 < c) (hap : a < p) (hcp : c < p)
    (hne : a ≠ c) (hnot : a+c ≠ p) :
    Apery.VG p (Family.node a - Family.node c)⁻¹ 0 := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hmul : 2*p ≤ p*p := Nat.mul_le_mul_right p hp2
  have hs : a+c < p^2 := by nlinarith
  have hv : padicValRat p (Family.node a - Family.node c) = 0 := by
    rw [Middle.node_depth p hne hs,
      Phase7Tail.tail_nodeCharge_eq p a c ha hc hap hcp hne]
    simp [hnot]
  have hz : Family.node a - Family.node c ≠ 0 :=
    sub_ne_zero.mpr (fun h => hne (Middle.node_injective h))
  have hunit := Apery.VG.inv (p := p) (q := Family.node a - Family.node c)
    (r := 0) hz (by simp [hv])
  simpa using hunit

/-- A cofactor evaluation is nonzero whenever its evaluation index is
distinct from every retained factor index. -/
theorem cofactor_eval_ne_zero (n a b t : ℕ)
    (hne : ∀ c ∈ ((Family.poles n).erase a).erase b, t ≠ c) :
    (cofactor n a b).eval (Family.node t) ≠ 0 := by
  classical
  unfold cofactor
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  apply Finset.prod_ne_zero_iff.mpr
  intro c hc
  exact sub_ne_zero.mpr (fun he => hne c hc (Middle.node_injective he))

/-- The cofactor evaluation is a p-unit if none of its factors is the
evaluation index or its complementary index modulo p. -/
theorem cofactor_eval_inverse (n p a b t : ℕ) [Fact p.Prime]
    (ht : 0 < t) (htp : t < p)
    (hindex : ∀ c ∈ ((Family.poles n).erase a).erase b,
      0 < c ∧ c < p ∧ t ≠ c ∧ t+c ≠ p) :
    Apery.VG p ((cofactor n a b).eval (Family.node t))⁻¹ 0 := by
  classical
  have hprod := Apery.VG.prod (p := p) (((Family.poles n).erase a).erase b)
    (f := fun c : ℕ => (Family.node t - Family.node c)⁻¹)
    (r := fun _ : ℕ => (0 : ℚ)) (by
      intro c hc
      obtain ⟨hc0, hcp, hne, hnot⟩ := hindex c hc
      exact node_difference_unit p t c ht hc0 htp hcp hne hnot)
  simpa only [cofactor, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Finset.prod_inv_distrib,
    Finset.sum_const_zero] using hprod

/-- A complementary pair's moment contribution is integral using the
explicit cofactor. The sole distinctness assumption is equivalent to the
node distinctness already required by the previous theorem. -/
theorem complementary_moment_pair (n p a b k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 12*n < p)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (ha8 : a ≤ 8*n) (hb8 : b ≤ 8*n)
    (hab : a+b=p) (hne : a ≠ b) :
    Apery.GV p
      (C (Family.residue n a * Family.node a ^ k) * Apery.poleValue a +
       C (Family.residue n b * Family.node b ^ k) * Apery.poleValue b) 0 := by
  classical
  have ha : a ∈ Family.poles n := Finset.mem_Icc.mpr ⟨by omega, ha8⟩
  have hb : b ∈ Family.poles n := Finset.mem_Icc.mpr ⟨by omega, hb8⟩
  have hca : ∀ c ∈ ((Family.poles n).erase a).erase b,
      0 < c ∧ c < p ∧ a ≠ c ∧ a+c ≠ p := by
    intro c hc
    have hc1 := Finset.mem_erase.mp hc
    have hc2 := Finset.mem_erase.mp hc1.2
    have hc3 := Finset.mem_Icc.mp hc2.2
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hcb : ∀ c ∈ ((Family.poles n).erase a).erase b,
      0 < c ∧ c < p ∧ b ≠ c ∧ b+c ≠ p := by
    intro c hc
    have hc1 := Finset.mem_erase.mp hc
    have hc2 := Finset.mem_erase.mp hc1.2
    have hc3 := Finset.mem_Icc.mp hc2.2
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hfa : Family.residue n a = (Family.D n ^ 4).eval (Family.node a) /
      ((Family.node a-Family.node b) * (cofactor n a b).eval (Family.node a)) := by
    change (Family.D n).eval (Family.node a)^4 / Middle.residueDen n a = _
    rw [residueDen_split_left n a b hb hne]
    simp only [Polynomial.eval_pow]
  have hfb : Family.residue n b = (Family.D n ^ 4).eval (Family.node b) /
      ((Family.node b-Family.node a) * (cofactor n a b).eval (Family.node b)) := by
    change (Family.D n).eval (Family.node b)^4 / Middle.residueDen n b = _
    rw [residueDen_split_right n a b ha hne]
    simp only [Polynomial.eval_pow]
  apply Phase8Tail.complementary_residue_moment_pair_of_cofactor n p a b k
    hn hp ha1 hb1 ha8 hb8 hab (cofactor n a b) (cofactor_gauss p n a b)
    (fun h => hne (Middle.node_injective h))
    (cofactor_eval_ne_zero n a b a (fun c hc => (hca c hc).2.2.1))
    (cofactor_eval_ne_zero n a b b (fun c hc => (hcb c hc).2.2.1))
    (cofactor_eval_inverse n p a b a (by omega) (by omega) hca)
    (cofactor_eval_inverse n p a b b (by omega) (by omega) hcb)
    hfa hfb

end
end KTheta.Phase9Tail
