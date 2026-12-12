import KTheta6N.Spine.KThetaHighUnpaired

/-! Candidate generalization of complementary pole integrality to p > 8n.
No local Lean execution. -/

open Polynomial Finset Filter
open scoped BigOperators
namespace KTheta.HighPairs
open TailPoleSum
noncomputable section

theorem residueDen_tail_le_one (n p a : ℕ) [Fact p.Prime]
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


theorem residue_tail_depth (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p) (ha : a ∈ Family.poles n) :
    Apery.VG p (Family.residue n a) (-1) := by
  have hden : Middle.residueDen n a ≠ 0 := Middle.residueDen_ne_zero n a
  have hdenval := residueDen_tail_le_one n p a hn hp ha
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


theorem complementary_residue_moment_pair (n p a b k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ha8 : a ≤ 8*n) (hb8 : b ≤ 8*n)
    (hab : a+b=p)
    (hra : Apery.VG p (Family.residue n a) (-1))
    (hrb : Apery.VG p (Family.residue n b) (-1))
    (hsum : Apery.VG p (Family.residue n a + Family.residue n b) 0) :
    Apery.GV p
      (C (Family.residue n a * Family.node a ^ k) * Apery.poleValue a +
       C (Family.residue n b * Family.node b ^ k) * Apery.poleValue b) 0 := by
  apply Phase5Tail.weighted_pair_integral p (Apery.poleValue a) (Apery.poleValue b)
    (Family.residue n a * Family.node a ^ k)
    (Family.residue n b * Family.node b ^ k)
  · exact Phase4Harmonic.poleValue_pair_depth n p a b hn (by omega) ha hb
      (by omega) (by omega) hab
  · exact CustomHigh.lowPole_integral n p b hn (by omega) hb (by omega)
  · simpa using hra.mul (Phase5Tail.node_power_integral p a k)
  · exact Phase5Tail.residue_weight_sum_integral n p a b k hab hrb hsum


theorem complementary_residue_moment_pair_of_cofactor
    (n p a b k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (ha8 : a ≤ 8*n) (hb8 : b ≤ 8*n)
    (ha : a ∈ Family.poles n) (hb : b ∈ Family.poles n)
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
  apply complementary_residue_moment_pair n p a b k hn hp
    ha1 hb1 ha8 hb8 hab
    (residue_tail_depth n p a hn hp ha)
    (residue_tail_depth n p b hn hp hb)
  exact Phase6Tail.actual_residue_pair_sum_of_cofactor n p a b H hH hne
    hHa hHb hHai hHbi hfa hfb


theorem complementary_moment_pair (n p a b k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (ha8 : a ≤ 8*n) (hb8 : b ≤ 8*n)
    (ha : a ∈ Family.poles n) (hb : b ∈ Family.poles n)
    (hab : a+b=p) (hne : a ≠ b) :
    Apery.GV p
      (C (Family.residue n a * Family.node a ^ k) * Apery.poleValue a +
       C (Family.residue n b * Family.node b ^ k) * Apery.poleValue b) 0 := by
  classical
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
  apply complementary_residue_moment_pair_of_cofactor n p a b k
    hn hp ha1 hb1 ha8 hb8 ha hb hab (Phase9Tail.cofactor n a b) (Phase9Tail.cofactor_gauss p n a b)
    (fun h => hne (Middle.node_injective h))
    (Phase9Tail.cofactor_eval_ne_zero n a b a (fun c hc => (hca c hc).2.2.1))
    (Phase9Tail.cofactor_eval_ne_zero n a b b (fun c hc => (hcb c hc).2.2.1))
    (Phase9Tail.cofactor_eval_inverse n p a b a (by omega) (by omega) hca)
    (Phase9Tail.cofactor_eval_inverse n p a b b (by omega) (by omega) hcb)
    hfa hfb



theorem partner_involutive (n p a : ℕ) (hp : 8*n < p)
    (ha : a ∈ Family.poles n) : partner n p (partner n p a) = a := by
  classical
  have ha' := Finset.mem_Icc.mp ha
  have hap : a ≤ p := by omega
  unfold partner
  by_cases h : p-a ∈ Family.poles n
  · rw [if_pos h]
    have hsub : p-(p-a)=a := by omega
    rw [hsub, if_pos ha]
  · rw [if_neg h, if_neg h]


theorem sum_partner (n p : ℕ) (hp : 8*n < p) (f : ℕ → ℚ[X]) :
    (∑ a ∈ Family.poles n, f (partner n p a)) =
      ∑ a ∈ Family.poles n, f a := by
  classical
  apply Finset.sum_bij (fun a _ => partner n p a)
  · intro a ha
    exact partner_mem n p a ha
  · intro a ha b hb hab
    have h := congrArg (partner n p) hab
    simpa only [partner_involutive n p a hp ha,
      partner_involutive n p b hp hb] using h
  · intro b hb
    exact ⟨partner n p b, partner_mem n p b hb,
      partner_involutive n p b hp hb⟩
  · intro a ha
    rfl


theorem poleTerm_add_partner (n p a k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p) (ha : a ∈ Family.poles n) :
    Apery.GV p (poleTerm n a k + poleTerm n (partner n p a) k) 0 := by
  classical
  have ha' := Finset.mem_Icc.mp ha
  have hap : a < p := by omega
  by_cases hpair : p-a ∈ Family.poles n
  · have hb := Finset.mem_Icc.mp hpair
    have hab : a + (p-a) = p := by omega
    have hp2 : 2 < p := by omega
    have hpprime : p.Prime := Fact.out
    have hne : a ≠ p-a := by
      intro heq
      have hd : 2 ∣ p := by
        refine ⟨a, ?_⟩
        omega
      have hd' := hpprime.eq_one_or_self_of_dvd 2 hd
      omega
    have h := complementary_moment_pair n p a (p-a) k hn hp
      (by omega) (by omega) ha'.2 hb.2 ha hpair hab hne
    simpa only [partner, if_pos hpair, poleTerm] using h
  · have h := HighUnpaired.moment_integral_of_unpaired n p a k hn hp ha hpair
    simpa only [partner, if_neg hpair, poleTerm] using h.add h


theorem pole_sum_integral (n p k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p) :
    Apery.GV p (∑ a ∈ Family.poles n, poleTerm n a k) 0 := by
  classical
  let F : ℚ[X] := ∑ a ∈ Family.poles n, poleTerm n a k
  have hsum : Apery.GV p
      (∑ a ∈ Family.poles n, (poleTerm n a k +
        poleTerm n (partner n p a) k)) 0 := by
    apply Apery.GV.sum
    intro a ha
    exact poleTerm_add_partner n p a k hn hp ha
  have he : (∑ a ∈ Family.poles n, (poleTerm n a k +
        poleTerm n (partner n p a) k)) = C (2:ℚ) * F := by
    dsimp only [F]
    rw [Finset.sum_add_distrib, sum_partner n p hp (fun x => poleTerm n x k)]
    simp only [map_ofNat]
    ring
  rw [he] at hsum
  have hp2 : 2 < p := by omega
  have htwo : Apery.VG p ((2:ℚ)⁻¹) 0 :=
    Phase3High.inverse_below_prime p 2 (by omega) hp2
  have h := Apery.GV.C_mul htwo hsum
  have hc : C ((2:ℚ)⁻¹) * (C (2:ℚ) * F) = F := by
    rw [← mul_assoc, ← Polynomial.C_mul]
    simp
  simpa only [zero_add, hc] using h


/-- Candidate closure of the final raw high-prime band. -/
theorem finalBand : HighBandAssembly.FinalBand := by
  intro n p hn hp h8 h12
  letI : Fact p.Prime := ⟨hp⟩
  unfold HighBandAssembly.RawDepth
  rw [HighBandArithmetic.after_eight_raw_charge n p h8]
  norm_cast
  apply P2High.delta_integral_of_pencil
  intro i j
  rw [TailAssembly.pencil_eq_pole_sum n i j]
  apply Apery.GV.add
  · exact Apery.GV.C (HighUnpaired.quotientMoment_above_eight n p
      (i.val+j.val) hn h8 (by have hi := i.isLt; have hj := j.isLt; omega))
  · exact pole_sum_integral n p (i.val+j.val) hn h8

end
end KTheta.HighPairs
