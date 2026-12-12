import KTheta6N.Spine.HighLocalPair
import KTheta6N.Spine.KThetaHighPairs

/-!
# Isolated low-pole backgrounds in the high-prime range

This candidate extends the isolated complementary-pair theorem to finite
collections of actual low poles. The collection's closure and absence of
other collisions remain explicit hypotheses. It does not prove that every
actual low-only square class has been collected, nor does it prove the
high-band determinant budget. External Lean compilation and audit are
required; no local Lean execution is performed.
-/

namespace KTheta.HighIsolatedBackground
open Polynomial Finset Filter
open scoped BigOperators
noncomputable section

/-- The actual low poles in this finite collection close under the retained
complement and have no collisions outside their singleton or pair class. -/
def IsolatedLowSet (n p : ℕ) (S : Finset ℕ) : Prop :=
  (∀ a ∈ S, a ∈ Family.poles n ∧ a < p) ∧
  (∀ a ∈ S, p-a ∈ Family.poles n → p-a ∈ S) ∧
  (∀ a ∈ S, if p-a ∈ Family.poles n then
      HighLocalPair.NoOtherCollision n p a (p-a)
    else ∀ c ∈ (Family.poles n).erase a, Middle.nodeCharge p a c = 0)

/-- Select the retained complement when it is present; otherwise fix the
isolated singleton. -/
def partner (n p a : ℕ) : ℕ :=
  if p-a ∈ Family.poles n then p-a else a

/-- The chosen partner stays in the specified low-pole collection. -/
theorem partner_mem (n p : ℕ) (S : Finset ℕ)
    (hS : IsolatedLowSet n p S) (a : ℕ) (ha : a ∈ S) :
    partner n p a ∈ S := by
  classical
  unfold partner
  split_ifs with h
  · exact hS.2.1 a ha h
  · exact ha

/-- Complementation acts as an involution on the actual low-pole collection. -/
theorem partner_involutive (n p : ℕ) (S : Finset ℕ)
    (hS : IsolatedLowSet n p S) (a : ℕ) (ha : a ∈ S) :
    partner n p (partner n p a) = a := by
  classical
  have haPole := (hS.1 a ha).1
  have hap := (hS.1 a ha).2
  unfold partner
  by_cases h : p-a ∈ Family.poles n
  · rw [if_pos h]
    have he : p-(p-a)=a := by omega
    rw [he, if_pos haPole]
  · rw [if_neg h, if_neg h]

/-- The involution is a permutation of this finite set and preserves sums. -/
theorem sum_partner (n p : ℕ) (S : Finset ℕ)
    (hS : IsolatedLowSet n p S) (f : ℕ → ℚ[X]) :
    (∑ a ∈ S, f (partner n p a)) = ∑ a ∈ S, f a := by
  classical
  apply Finset.sum_bij (fun a _ => partner n p a)
  · intro a ha
    exact partner_mem n p S hS a ha
  · intro a ha b hb hab
    have h := congrArg (partner n p) hab
    simpa only [partner_involutive n p S hS a ha,
      partner_involutive n p S hS b hb] using h
  · intro b hb
    exact ⟨partner n p b, partner_mem n p S hS b hb,
      partner_involutive n p S hS b hb⟩
  · intro a ha
    rfl

/-- If every other retained node has zero p-charge relative to a low pole,
the inverse of its actual residue denominator is integral. -/
theorem inverse_residueDen_of_zero_charge (n p a : ℕ) [Fact p.Prime]
    (ha : a ∈ Family.poles n) (hsq : 16*n < p^2)
    (hzero : ∀ c ∈ (Family.poles n).erase a,
      Middle.nodeCharge p a c = 0) :
    Apery.VG p (Middle.residueDen n a)⁻¹ 0 := by
  classical
  have ha' := Finset.mem_Icc.mp ha
  have hprod := Apery.VG.prod (p := p) ((Family.poles n).erase a)
    (f := fun c : ℕ => (Family.node a - Family.node c)⁻¹)
    (r := fun _ : ℕ => (0 : ℚ)) (by
      intro c hc
      have hc' := Finset.mem_erase.mp hc
      have hcI := Finset.mem_Icc.mp hc'.2
      apply HighLocalPair.inverse_node_difference_of_charge_zero p a c
        (Ne.symm hc'.1)
      · omega
      · exact hzero c hc)
  simpa only [Middle.residueDen, Finset.prod_inv_distrib,
    Finset.sum_const_zero] using hprod

/-- An isolated low singleton has an integral actual pole moment. -/
theorem singleton_moment_integral (n p a k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 3*n < p) (ha : a ∈ Family.poles n) (hap : a < p)
    (hzero : ∀ c ∈ (Family.poles n).erase a,
      Middle.nodeCharge p a c = 0) :
    Apery.GV p (TailPoleSum.poleTerm n a k) 0 := by
  have ha' := Finset.mem_Icc.mp ha
  have hsq : 16*n < p^2 :=
    Normalization.Profile.frozen_high_square_separation n p hn hp
  have hden := inverse_residueDen_of_zero_charge n p a ha hsq hzero
  have hnum : Apery.VG p ((Family.D n ^ 4).eval (Family.node a)) 0 :=
    Apery.VG.eval (Phase6Tail.numerator_gauss_integral p n)
      (by simpa using Phase5Tail.node_power_integral p a 1)
  have hr : Apery.VG p (Family.residue n a) 0 := by
    have h := hnum.mul hden
    simpa only [Family.residue, Middle.residueDen, Polynomial.eval_pow,
      div_eq_mul_inv, zero_add] using h
  have hw : Apery.VG p (Family.residue n a * Family.node a ^ k) 0 := by
    simpa only [zero_add] using hr.mul (Phase5Tail.node_power_integral p a k)
  have hfun := CustomHigh.lowPole_integral n p a hn hp (by omega) hap
  simpa only [TailPoleSum.poleTerm, zero_add] using (Apery.GV.C_mul hw hfun)

/-- Pair the pole with its actual complement, or use the singleton twice.
The geometric class-isolation assumptions are exactly those in IsolatedLowSet. -/
theorem poleTerm_add_partner_integral (n p k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 3*n < p) (S : Finset ℕ)
    (hS : IsolatedLowSet n p S) (a : ℕ) (ha : a ∈ S) :
    Apery.GV p (TailPoleSum.poleTerm n a k +
      TailPoleSum.poleTerm n (partner n p a) k) 0 := by
  classical
  have haPole := (hS.1 a ha).1
  have hap := (hS.1 a ha).2
  have haI := Finset.mem_Icc.mp haPole
  by_cases hpair : p-a ∈ Family.poles n
  · have hbI := Finset.mem_Icc.mp hpair
    have hb0 : 0 < p-a := by omega
    have hbp : p-a < p := by omega
    have hab : a+(p-a)=p := by omega
    have hp2 : 2 < p := by omega
    have hne : a ≠ p-a := by
      intro he
      have hd : 2 ∣ p := ⟨a, by omega⟩
      have hprime := (Fact.out : p.Prime).eq_one_or_self_of_dvd 2 hd
      omega
    have hother : HighLocalPair.NoOtherCollision n p a (p-a) := by
      have hh := hS.2.2 a ha
      simpa only [if_pos hpair] using hh
    have hh := HighLocalPair.complementary_pair_moment_integral n p a (p-a) k
      hn hp haPole hpair (by omega) hb0 hap hbp hab hne hother
    simpa only [partner, if_pos hpair, TailPoleSum.poleTerm] using hh
  · have hzero : ∀ c ∈ (Family.poles n).erase a,
        Middle.nodeCharge p a c = 0 := by
      have hh := hS.2.2 a ha
      simpa only [if_neg hpair] using hh
    have hh := singleton_moment_integral n p a k hn hp haPole hap hzero
    simpa only [partner, if_neg hpair] using hh.add hh

/-- Every isolated low-only collection has integral actual pole-moment sum.
This assumes, but does not prove, the classification of the full low set. -/
theorem isolated_low_sum_integral (n p k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 3*n < p) (S : Finset ℕ)
    (hS : IsolatedLowSet n p S) :
    Apery.GV p (∑ a ∈ S, TailPoleSum.poleTerm n a k) 0 := by
  classical
  let F : ℚ[X] := ∑ a ∈ S, TailPoleSum.poleTerm n a k
  have hsum : Apery.GV p
      (∑ a ∈ S, (TailPoleSum.poleTerm n a k +
        TailPoleSum.poleTerm n (partner n p a) k)) 0 := by
    apply Apery.GV.sum
    intro a ha
    exact poleTerm_add_partner_integral n p k hn hp S hS a ha
  have he : (∑ a ∈ S, (TailPoleSum.poleTerm n a k +
      TailPoleSum.poleTerm n (partner n p a) k)) = C (2:ℚ) * F := by
    dsimp only [F]
    rw [Finset.sum_add_distrib, sum_partner n p S hS (fun a => TailPoleSum.poleTerm n a k)]
    simp only [map_ofNat]
    ring
  rw [he] at hsum
  have hp2 : 2 < p := by omega
  have htwo : Apery.VG p ((2:ℚ)⁻¹) 0 :=
    Phase3High.inverse_below_prime p 2 (by omega) hp2
  have hh := Apery.GV.C_mul htwo hsum
  have hc : C ((2:ℚ)⁻¹) * (C (2:ℚ) * F) = F := by
    rw [← mul_assoc, ← Polynomial.C_mul]
    simp
  simpa only [zero_add, hc] using hh

end
end KTheta.HighIsolatedBackground
