import KTheta6N.Spine.LHighLate

/-! Candidate complementary-pole cancellation above the complete pole range.
The local proof is adapted to the existing frozen denominator and pole
functional. No Lean compilation or axiom audit has been performed here. -/

open Polynomial Finset Filter
open scoped BigOperators
namespace KTheta.NextThree.HighPairs
noncomputable section

/-- Above all poles, at most one retained node difference is divisible by p. -/
theorem residueDen_valuation_le_one (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p) (ha : a ∈ Family.poles n) :
    padicValRat p (Middle.residueDen n a) ≤ 1 := by
  classical
  have ha' := Finset.mem_Icc.mp ha
  have ha0 : 0 < a := by omega
  have hap : a < p := by omega
  have hp2 : 2 ≤ p := by omega
  have hnp : 2*n ≤ n*p := by
    have h := Nat.mul_le_mul_left n hp2
    nlinarith
  have hmul := Nat.mul_lt_mul_of_pos_right hp (by omega : 0 < p)
  have hsq : 16*n < p^2 := by nlinarith
  rw [Middle.residueDen_depth n p a ha hsq]
  unfold Middle.residueCharge
  calc
    _ ≤ ∑ b ∈ (Family.poles n).erase a, (if b=p-a then (1 : ℤ) else 0) := by
      apply Finset.sum_le_sum
      intro b hb
      have hb' := Finset.mem_Icc.mp (Finset.mem_erase.mp hb).2
      have hne : a ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
      rw [Phase7Tail.tail_nodeCharge_eq p a b ha0 (by omega) hap (by omega) hne]
      have he : a+b=p ↔ b=p-a := by omega
      simp only [he, le_refl]
    _ ≤ 1 := by
      by_cases hm : p-a ∈ (Family.poles n).erase a <;> simp [hm]

/-- Each individual actual residue has depth at least -1 in the late band. -/
theorem residue_depth (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p) (ha : a ∈ Family.poles n) :
    Apery.VG p (Family.residue n a) (-1) := by
  have hden : Middle.residueDen n a ≠ 0 := Middle.residueDen_ne_zero n a
  have hdenval := residueDen_valuation_le_one n p a hn hp ha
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
    have hh : (-1 : ℤ) ≤
        padicValRat p ((Family.D n ^ 4).eval (Family.node a)) -
          padicValRat p (Middle.residueDen n a) := by omega
    exact_mod_cast hh

/-- Complementary retained pole terms cancel using their concrete cofactor. -/
theorem complementary_moment_pair (n p a b k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p)
    (ha : a ∈ Family.poles n) (hb : b ∈ Family.poles n)
    (hab : a+b=p) (hne : a ≠ b) :
    Apery.GV p
      (C (Family.residue n a * Family.node a ^ k) * Apery.poleValue a +
       C (Family.residue n b * Family.node b ^ k) * Apery.poleValue b) 0 := by
  classical
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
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
      ((Family.node a-Family.node b) * (Phase9Tail.cofactor n a b).eval (Family.node a)) := by
    change (Family.D n).eval (Family.node a)^4 / Middle.residueDen n a = _
    rw [Phase9Tail.residueDen_split_left n a b hb hne]
    simp only [Polynomial.eval_pow]
  have hfb : Family.residue n b = (Family.D n ^ 4).eval (Family.node b) /
      ((Family.node b-Family.node a) * (Phase9Tail.cofactor n a b).eval (Family.node b)) := by
    change (Family.D n).eval (Family.node b)^4 / Middle.residueDen n b = _
    rw [Phase9Tail.residueDen_split_right n a b ha hne]
    simp only [Polynomial.eval_pow]
  have hsum := Phase6Tail.actual_residue_pair_sum_of_cofactor n p a b
    (Phase9Tail.cofactor n a b) (Phase9Tail.cofactor_gauss p n a b)
    (fun h => hne (Middle.node_injective h))
    (Phase9Tail.cofactor_eval_ne_zero n a b a (fun c hc => (hca c hc).2.2.1))
    (Phase9Tail.cofactor_eval_ne_zero n a b b (fun c hc => (hcb c hc).2.2.1))
    (Phase9Tail.cofactor_eval_inverse n p a b a (by omega) (by omega) hca)
    (Phase9Tail.cofactor_eval_inverse n p a b b (by omega) (by omega) hcb)
    hfa hfb
  apply Phase5Tail.weighted_pair_integral p (Apery.poleValue a) (Apery.poleValue b)
    (Family.residue n a * Family.node a ^ k)
    (Family.residue n b * Family.node b ^ k)
  · exact Phase4Harmonic.poleValue_pair_depth n p a b hn (by omega) (by omega) (by omega)
      (by omega) (by omega) hab
  · exact CustomHigh.lowPole_integral n p b hn (by omega) (by omega) (by omega)
  · simpa using (residue_depth n p a hn hp ha).mul (Phase5Tail.node_power_integral p a k)
  · exact Phase5Tail.residue_weight_sum_integral n p a b k hab
      (residue_depth n p b hn hp hb) hsum

/-- Every lower complementary pair is integral in the full late band. -/
theorem lower_pair_integral (n p k a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p)
    (ha : a ∈ Advance.Tail.lowerPairs n p) :
    Apery.GV p (Advance.Tail.momentTerm n k a +
      Advance.Tail.momentTerm n k (p-a)) 0 := by
  have h := Finset.mem_filter.mp ha
  have ha' := Finset.mem_Icc.mp h.1
  have hb' := Finset.mem_Icc.mp h.2.1
  have hab : a+(p-a)=p := by omega
  have hne : a ≠ p-a := by omega
  simpa only [Advance.Tail.momentTerm] using
    complementary_moment_pair n p a (p-a) k hn hp h.1 h.2.1 hab hne

/-- Unconditional candidate for the entire actual late-band pencil. -/
theorem pencil_integral (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p) :
    ∀ i j : Fin (6*n), Apery.GV p (Family.pencil n i j) 0 := by
  apply Large.HighLate.pencil_integral_of_pairs n p hn hp
  intro k hk a ha
  exact lower_pair_integral n p k a hn hp ha

/-- Consequently the actual raw determinant is integral above all poles. -/
theorem delta_integral (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p) : Apery.GV p (Family.delta n) 0 :=
  P2High.delta_integral_of_pencil n p (pencil_integral n p hn hp)

end
end KTheta.NextThree.HighPairs
