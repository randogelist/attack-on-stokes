import KTheta6N.Spine.KThetaTailIntegerLift
import Mathlib.NumberTheory.Bernoulli

/-!
# Tail Bernoulli moment bound

Uncompiled candidate for the exact bounded Bernoulli moment input. It uses
`Bernoulli.vonStaudt_clausen`; the valuation lower bound is derived directly
from that theorem and does not use `Bernoulli.padicValRat_bernoulli`. No local Lean invocation was made.
-/
open Polynomial Finset Filter
open scoped BigOperators
namespace KTheta.TailBernoulli
noncomputable section

/-- A prime distinct from p has p-integral reciprocal. -/
theorem inverse_other_prime (p q : ℕ) [Fact p.Prime]
    (hq : q.Prime) (hne : q ≠ p) : Apery.VG p ((q : ℚ)⁻¹) 0 := by
  have hp := (Fact.out : p.Prime)
  have hpnd : ¬ p ∣ q := by
    intro hd
    have h := hq.eq_one_or_self_of_dvd p hd
    rcases h with h | h
    · exact hp.ne_one h
    · exact hne h.symm
  have hzero : padicValNat p q = 0 :=
    padicValNat.eq_zero_iff.mpr (Or.inr (Or.inr hpnd))
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hv : (padicValRat p (q : ℚ) : ℚ) ≤ 0 := by
    rw [padicValRat.of_nat, hzero]
    norm_num
  simpa using Apery.VG.inv hq0 hv

/-- The nondividing half of von Staudt--Clausen: when p−1 does not divide
the even index, the corresponding Bernoulli number is p-integral. -/
theorem bernoulli_integral_of_not_dvd (p e : ℕ) [Fact p.Prime]
    (hnd : ¬ p-1 ∣ 2*(e+1)) :
    Apery.VG p (_root_.bernoulli (2*(e+1))) 0 := by
  classical
  let s := (Finset.range (2*(e+1)+2)).filter
    (fun q => q.Prime ∧ q-1 ∣ 2*(e+1))
  have hs : Apery.VG p (∑ q ∈ s, (1 : ℚ) / q) 0 := by
    apply Apery.VG.sum
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hne : q ≠ p := by
      intro heq
      subst q
      exact hnd hq'.2.2
    simpa only [one_div] using inverse_other_prime p q hq'.2.1 hne
  have hi : Apery.VG p
      (_root_.bernoulli (2*(e+1)) + ∑ q ∈ s, (1 : ℚ) / q) 0 := by
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen (e+1)
    have hz' : (z : ℚ) = _root_.bernoulli (2*(e+1)) + ∑ q ∈ s, (1 : ℚ) / q := by
      simpa only [s] using hz
    rw [← hz']
    exact Apery.VG.intCast z
  have h := hi.sub hs
  simpa only [add_sub_cancel_right] using h

/-- The von Staudt--Clausen formula gives the uniform lower bound -1
for every prime, including primes in the reciprocal sum. -/
theorem bernoulli_lower_bound (p e : ℕ) [Fact p.Prime] :
    Apery.VG p (_root_.bernoulli (2*(e+1))) (-1) := by
  classical
  let s := (Finset.range (2*(e+1)+2)).filter
    (fun q => q.Prime ∧ q-1 ∣ 2*(e+1))
  have hs : Apery.VG p (∑ q ∈ s, (1 : ℚ) / q) (-1) := by
    apply Apery.VG.sum
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    by_cases heq : q = p
    · subst q
      simpa using (Apery.VG.primePow (p := p) (-1 : ℤ))
    · have h := inverse_other_prime p q hq'.2.1 heq
      simpa only [one_div] using h.mono (by norm_num : (-1 : ℚ) ≤ 0)
  have hi : Apery.VG p
      (_root_.bernoulli (2*(e+1)) + ∑ q ∈ s, (1 : ℚ) / q) (-1) := by
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen (e+1)
    have hz' : (z : ℚ) = _root_.bernoulli (2*(e+1)) + ∑ q ∈ s, (1 : ℚ) / q := by
      simpa only [s] using hz
    rw [← hz']
    exact (Apery.VG.intCast (p := p) z).mono (by norm_num)
  have h := hi.sub hs
  simpa only [add_sub_cancel_right] using h

/-- A multiple of p−1 in the tail moment range is exactly p−1. -/
theorem even_multiple_eq (n p e : ℕ) (hn : 2 ≤ n) (hp : 12*n < p)
    (he : e ≤ 9*n-2) (hdiv : p-1 ∣ 2*(e+1)) :
    2*(e+1) = p-1 := by
  obtain ⟨k, hk⟩ := hdiv
  have hp1 : 1 ≤ p-1 := by omega
  have hm0 : 0 < 2*(e+1) := by omega
  have hm2 : 2*(e+1) < 2*(p-1) := by omega
  have hk0 : 0 < k := by
    by_contra h
    have hkz : k=0 := by omega
    simp [hkz] at hk
  have hk2 : k < 2 := by
    by_contra h
    have hm := Nat.mul_le_mul_left (p-1) (show 2 ≤ k by omega)
    nlinarith [hk]
  have hk1 : k=1 := by omega
  simpa [hk1] using hk

/-- The concrete Bernoulli moment is p-integral throughout the exact tail
range and bounded polynomial degree. -/
theorem boundedMoment (n p e : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 12*n < p) (he : e ≤ 9*n-2) :
    Apery.VG p (Family.moment e) 0 := by
  have hp24 : 24 < p := by omega
  have h24 : Apery.VG p ((24 : ℚ)⁻¹) 0 :=
    Phase3High.inverse_below_prime p 24 (by omega) hp24
  have hsign : Apery.VG p ((-1 : ℚ)^e) 0 := by
    simpa using (Apery.VG.intCast (p := p) (-1)).pow e
  have hfac2 : Apery.VG p (((2*e+4 : ℕ) : ℚ)) 0 := Apery.VG.natCast _
  have hfac3 : Apery.VG p (((2*e+5 : ℕ) : ℚ)) 0 := Apery.VG.natCast _
  have heq : 2*(e+1)=2*e+2 := by omega
  by_cases hd : p-1 ∣ 2*(e+1)
  · have hm := even_multiple_eq n p e hn hp he hd
    have hfac1eq : 2*e+3=p := by omega
    have hfac1 : Apery.VG p (((2*e+3 : ℕ) : ℚ)) 1 := by
      rw [hfac1eq]
      simpa only [zpow_one, Int.cast_one] using Apery.VG.primePow (p := p) (1 : ℤ)
    have hb := bernoulli_lower_bound p e
    rw [heq] at hb
    have h := ((((hsign.mul hb).mul hfac1).mul hfac2).mul hfac3).mul h24
    simpa only [Family.moment, div_eq_mul_inv, zero_add, add_zero,
      neg_add_cancel] using h
  · have hb := bernoulli_integral_of_not_dvd p e hd
    rw [heq] at hb
    have hfac1 : Apery.VG p (((2*e+3 : ℕ) : ℚ)) 0 := Apery.VG.natCast _
    have h := ((((hsign.mul hb).mul hfac1).mul hfac2).mul hfac3).mul h24
    simpa only [Family.moment, div_eq_mul_inv, zero_add, add_zero] using h

/-- Candidate discharge of the bounded moments proposition. -/
theorem boundedMomentsIntegral : TailQuotientDegree.BoundedMomentsIntegral := by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  intro p hp htail e he
  letI : Fact p.Prime := ⟨hp⟩
  exact boundedMoment n p e hn htail he

/-- Candidate unconditional tail coefficient input. A matching external Lean
run and theorem-level audit are required before this is considered proved. -/
theorem tailCoefficients : CustomChain.TailCoefficients :=
  TailIntegerLift.tailCoefficients_of_boundedMoments boundedMomentsIntegral

end
end KTheta.TailBernoulli
