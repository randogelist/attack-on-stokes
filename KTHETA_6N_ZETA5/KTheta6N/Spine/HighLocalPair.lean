import KTheta6N.Spine.P9Tail
import KTheta6N.Spine.KThetaHighCollisionArithmetic
import KTheta6N.Spine.NextHigh

/-!
# Complementary low-only classes in the high-prime band

Candidate for the external Lean 4.33.0 build. The ambient p-adic no-other-
collision condition is explicit; this file does not assert the global class
partition, determinant budgets, or `CustomChain.HighCoefficients`.
No local Lean execution, axiom or admission is used.
-/

namespace KTheta.HighLocalPair
open Polynomial Finset
open scoped BigOperators
noncomputable section

/-- No third retained node collides with either member of the pair.  The
condition allows other retained poles to exceed p, provided their node charge
is zero. -/
def NoOtherCollision (n p a b : ℕ) : Prop :=
  ∀ c ∈ ((Family.poles n).erase a).erase b,
    Middle.nodeCharge p a c = 0 ∧ Middle.nodeCharge p b c = 0

/-- Same-sign and opposite-sign nondivisibility imply zero node charge. -/
theorem nodeCharge_zero_of_not_dvd (p a c : ℕ)
    (hdiff : ¬ p ∣ (if a < c then c-a else a-c))
    (hsum : ¬ p ∣ a+c) : Middle.nodeCharge p a c = 0 := by
  by_cases h : a < c
  · have hd : ¬ p ∣ c-a := by simpa only [if_pos h] using hdiff
    simp [Middle.nodeCharge, Middle.digit, h, hd, hsum]
  · have hd : ¬ p ∣ a-c := by simpa only [if_neg h] using hdiff
    simp [Middle.nodeCharge, Middle.digit, h, hd, hsum]

/-- An explicit absence of both signs of p-divisibility yields the
no-other-collision condition used by the paired moment theorem. -/
theorem noOtherCollision_of_not_dvd (n p a b : ℕ)
    (h : ∀ c ∈ ((Family.poles n).erase a).erase b,
      (¬ p ∣ (if a < c then c-a else a-c)) ∧ (¬ p ∣ a+c) ∧
      (¬ p ∣ (if b < c then c-b else b-c)) ∧ (¬ p ∣ b+c)) :
    NoOtherCollision n p a b := by
  intro c hc
  obtain ⟨had, has, hbd, hbs⟩ := h c hc
  exact ⟨nodeCharge_zero_of_not_dvd p a c had has,
    nodeCharge_zero_of_not_dvd p b c hbd hbs⟩

/-- Zero charge gives a unit node difference, including when the other pole
lies above p. -/
theorem inverse_node_difference_of_charge_zero
    (p a c : ℕ) [Fact p.Prime] (hne : a ≠ c)
    (hsq : a+c < p^2) (hcharge : Middle.nodeCharge p a c = 0) :
    Apery.VG p (Family.node a - Family.node c)⁻¹ 0 := by
  have hval : padicValRat p (Family.node a - Family.node c) = 0 := by
    rw [Middle.node_depth p hne hsq, hcharge]
  have hnz : Family.node a - Family.node c ≠ 0 :=
    sub_ne_zero.mpr (fun he => hne (Middle.node_injective he))
  have h := Apery.VG.inv (p := p) (q := Family.node a - Family.node c)
    (r := 0) hnz (by simp [hval])
  simpa using h

/-- The actual two-pole cofactor has inverse depth zero at a chosen node
if every remaining retained pole has zero charge there. -/
theorem cofactor_inverse_of_charge_zero
    (n p a b t : ℕ) [Fact p.Prime]
    (ht : t ∈ Family.poles n) (hsq : 16*n < p^2)
    (hzero : ∀ c ∈ ((Family.poles n).erase a).erase b,
      t ≠ c ∧ Middle.nodeCharge p t c = 0) :
    Apery.VG p ((Phase9Tail.cofactor n a b).eval (Family.node t))⁻¹ 0 := by
  classical
  have ht' := Finset.mem_Icc.mp ht
  have hprod := Apery.VG.prod (p := p) (((Family.poles n).erase a).erase b)
    (f := fun c : ℕ => (Family.node t - Family.node c)⁻¹)
    (r := fun _ : ℕ => (0 : ℚ)) (by
      intro c hc
      have hc' := Finset.mem_Icc.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
      have hh := hzero c hc
      apply inverse_node_difference_of_charge_zero p t c hh.1
      · omega
      · exact hh.2)
  simpa only [Phase9Tail.cofactor, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Finset.prod_inv_distrib,
    Finset.sum_const_zero] using hprod

/-- If the complementary partner is the sole charged node, the actual
residue denominator has valuation exactly one. -/
theorem residueDen_depth_one_of_single_collision
    (n p t mate : ℕ) [Fact p.Prime]
    (ht : t ∈ Family.poles n) (hmate : mate ∈ Family.poles n)
    (hne : t ≠ mate) (hsq : 16*n < p^2)
    (hone : Middle.nodeCharge p t mate = 1)
    (hzero : ∀ c ∈ (Family.poles n).erase t,
      c ≠ mate → Middle.nodeCharge p t c = 0) :
    padicValRat p (Middle.residueDen n t) = 1 := by
  classical
  have hm : mate ∈ (Family.poles n).erase t :=
    Finset.mem_erase.mpr ⟨hne.symm, hmate⟩
  rw [Middle.residueDen_depth n p t ht hsq]
  unfold Middle.residueCharge
  calc
    _ = Middle.nodeCharge p t mate := by
      apply Finset.sum_eq_single mate
      · intro c hc hcm
        exact hzero c hc hcm
      · intro hnot
        exact False.elim (hnot hm)
    _ = 1 := hone

/-- An exact denominator valuation of one gives the actual frozen residue
at least depth -1, including a vanishing numerator. -/
theorem residue_depth_of_denominator_one
    (n p a : ℕ) [Fact p.Prime]
    (hdenval : padicValRat p (Middle.residueDen n a) = 1) :
    Apery.VG p (Family.residue n a) (-1) := by
  have hden : Middle.residueDen n a ≠ 0 := Middle.residueDen_ne_zero n a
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
    rw [padicValRat.div hz hden, hdenval]
    have hh : (-1 : ℤ) ≤ padicValRat p ((Family.D n ^ 4).eval (Family.node a)) - 1 := by omega
    exact_mod_cast hh

/-- In the actual high window, an isolated complementary low-pole pair is
p-integral in every polynomial moment. Only the actual no-other-collision
condition remains to be supplied by the global square-class partition. -/
theorem complementary_pair_moment_integral
    (n p a b k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 3*n < p)
    (ha : a ∈ Family.poles n) (hb : b ∈ Family.poles n)
    (ha0 : 0 < a) (hb0 : 0 < b) (hap : a < p) (hbp : b < p)
    (hab : a+b=p) (hne : a ≠ b) (hother : NoOtherCollision n p a b) :
    Apery.GV p
      (C (Family.residue n a * Family.node a ^ k) * Apery.poleValue a +
       C (Family.residue n b * Family.node b ^ k) * Apery.poleValue b) 0 := by
  classical
  have hsq : 16*n < p^2 :=
    Normalization.Profile.frozen_high_square_separation n p hn hp
  have hba : ((Family.poles n).erase a).erase b =
      ((Family.poles n).erase b).erase a := by
    ext c
    simp only [Finset.mem_erase]
    tauto
  have hqa : Middle.nodeCharge p a b = 1 := by
    rw [Phase7Tail.tail_nodeCharge_eq p a b ha0 hb0 hap hbp hne]
    simp [hab]
  have hqb : Middle.nodeCharge p b a = 1 := by
    rw [Phase7Tail.tail_nodeCharge_eq p b a hb0 ha0 hbp hap hne.symm]
    have hba' : b+a=p := by omega
    simp [hba']
  have hzeroa : ∀ c ∈ (Family.poles n).erase a,
      c ≠ b → Middle.nodeCharge p a c = 0 := by
    intro c hc hcb
    exact (hother c (Finset.mem_erase.mpr ⟨hcb, hc⟩)).1
  have hzerob : ∀ c ∈ (Family.poles n).erase b,
      c ≠ a → Middle.nodeCharge p b c = 0 := by
    intro c hc hca
    have hm : c ∈ ((Family.poles n).erase a).erase b := by
      rw [hba]
      exact Finset.mem_erase.mpr ⟨hca, hc⟩
    exact (hother c hm).2
  have hda := residueDen_depth_one_of_single_collision n p a b ha hb hne hsq hqa hzeroa
  have hdb := residueDen_depth_one_of_single_collision n p b a hb ha hne.symm hsq hqb hzerob
  have hra := residue_depth_of_denominator_one n p a hda
  have hrb := residue_depth_of_denominator_one n p b hdb
  have hca : ∀ c ∈ ((Family.poles n).erase a).erase b,
      a ≠ c ∧ Middle.nodeCharge p a c = 0 := by
    intro c hc
    exact ⟨Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1, (hother c hc).1⟩
  have hcb : ∀ c ∈ ((Family.poles n).erase a).erase b,
      b ≠ c ∧ Middle.nodeCharge p b c = 0 := by
    intro c hc
    exact ⟨Ne.symm (Finset.mem_erase.mp hc).1, (hother c hc).2⟩
  have hai := cofactor_inverse_of_charge_zero n p a b a ha hsq hca
  have hbi := cofactor_inverse_of_charge_zero n p a b b hb hsq hcb
  have hnza := Phase9Tail.cofactor_eval_ne_zero n a b a (fun c hc => (hca c hc).1)
  have hnzb := Phase9Tail.cofactor_eval_ne_zero n a b b (fun c hc => (hcb c hc).1)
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
    (fun he => hne (Middle.node_injective he)) hnza hnzb hai hbi hfa hfb
  apply Phase5Tail.weighted_pair_integral p (Apery.poleValue a) (Apery.poleValue b)
    (Family.residue n a * Family.node a ^ k)
    (Family.residue n b * Family.node b ^ k)
  · exact Phase4Harmonic.poleValue_pair_depth n p a b hn hp (by omega) (by omega) hap hbp hab
  · exact CustomHigh.lowPole_integral n p b hn hp (by omega) hbp
  · simpa using hra.mul (Phase5Tail.node_power_integral p a k)
  · exact Phase5Tail.residue_weight_sum_integral n p a b k hab hrb hsum

end
end KTheta.HighLocalPair
