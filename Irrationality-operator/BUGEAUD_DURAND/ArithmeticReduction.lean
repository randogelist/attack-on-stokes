import BUGEAUD_DURAND.UpperShellPrelean
import BUGEAUD_DURAND.NativeCore
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! Native arithmetic separation and exact Möbius selector for the
actual Bugeaud–Durand hit alphabet. This proves finite identities and a
terminal necessary condition; it does not assert either open estimate. -/
namespace BugeaudDurand.ArithmeticReduction

open Set
open scoped BigOperators ArithmeticFunction.Moebius
open BugeaudDurand.Prefix BugeaudDurand.Native
open BugeaudDurand.UpperShell

noncomputable section

/-- Two reduced natural fractions with positive denominators and
equal cross products have identical numerator-denominator pairs. -/
theorem BD_reduced_cross_injective {p q p' q' : ℕ}
    (hq : 0 < q) (hq' : 0 < q')
    (hc : Nat.Coprime p q) (hc' : Nat.Coprime p' q')
    (he : p*q' = p'*q) : (q,p) = (q',p') := by
  have hd : q ∣ p*q' := ⟨p',by rw [he,mul_comm]⟩
  have hd' : q' ∣ p'*q := ⟨p,by rw [← he,mul_comm]⟩
  have hqq : q ∣ q' := hc.symm.dvd_of_dvd_mul_left hd
  have hq'q : q' ∣ q := hc'.symm.dvd_of_dvd_mul_left hd'
  have eqQ : q = q' := Nat.dvd_antisymm hqq hq'q
  subst q'
  have eqP : p = p' := Nat.mul_right_cancel hq he
  exact Prod.ext rfl eqP

/-- Unpack the literal filtered finite cutout. -/
theorem BD_hit_data {m Q c : ℕ} {a : Word m} {qp : ℕ × ℕ}
    (h : qp ∈ hitPairs Q c a) :
    Q ≤ qp.1 ∧ qp.1 < 2*Q ∧ qp.2 ≤ qp.1 ∧ Nat.Coprime qp.2 qp.1 ∧
    |(qp.1:ℤ)*(ternaryNumerator a:ℤ)-(3:ℤ)^m*(qp.2:ℤ)| ≤ (c:ℤ)*(qp.1:ℤ) := by
  classical
  unfold hitPairs at h
  obtain ⟨hprod,hb⟩ := Finset.mem_filter.mp h
  have hi := Finset.mem_Ico.mp (Finset.mem_product.mp hprod).1
  exact ⟨hi.1,hi.2,hb.1,hb.2.1,hb.2.2⟩

/-- At sufficiently fine ternary levels there is at most one reduced
rational hit in every word. No cancellation estimate is used. -/
theorem BD_hit_pair_unique {m Q c : ℕ} (a : Word m) (hQ : 0 < Q)
    (hscale : 8*c*Q^2 < 3^m) {x y : ℕ × ℕ}
    (hx : x ∈ hitPairs Q c a) (hy : y ∈ hitPairs Q c a) :
    x = y := by
  obtain ⟨hxlo,hxhi,hxp,hxc,hxr⟩ := BD_hit_data hx
  obtain ⟨hylo,hyhi,hyp,hyc,hyr⟩ := BD_hit_data hy
  have hle : x.1*y.1 ≤ (2*Q)*(2*Q) := Nat.mul_le_mul hxhi.le hyhi.le
  have hs : 2*c*x.1*y.1 < 3^m := by
    calc
      _ = (2*c)*(x.1*y.1) := by ring
      _ ≤ (2*c)*((2*Q)*(2*Q)) := Nat.mul_le_mul_left _ hle
      _ = 8*c*Q^2 := by ring
      _ < _ := hscale
  have hsI : (2:ℤ)*(c:ℤ)*(x.1:ℤ)*(y.1:ℤ) < (3:ℤ)^m := by exact_mod_cast hs
  have he := BD_cross_unique ((3:ℤ)^m) (ternaryNumerator a:ℤ)
    (x.2:ℤ) (y.2:ℤ) (x.1:ℤ) (y.1:ℤ) (c:ℤ)
    (by positivity) (by positivity) (by positivity) hsI hxr hyr
  have heN : x.2*y.1 = y.2*x.1 := by exact_mod_cast he
  have hh := BD_reduced_cross_injective (hQ.trans_le hxlo) (hQ.trans_le hylo) hxc hyc heN
  exact Prod.ext (congrArg Prod.fst hh) (congrArg Prod.snd hh)

theorem BD_hit_multiplicity_le_one {m Q c : ℕ} (a : Word m)
    (hQ : 0 < Q) (hscale : 8*c*Q^2 < 3^m) :
    hitMultiplicity Q c a ≤ 1 := by
  unfold hitMultiplicity
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact BD_hit_pair_unique a hQ hscale hx hy

theorem BD_hit_multiplicity_binary {m Q c : ℕ} (a : Word m)
    (hQ : 0 < Q) (hscale : 8*c*Q^2 < 3^m) :
    hitMultiplicity Q c a = 0 ∨ hitMultiplicity Q c a = 1 := by
  have h := BD_hit_multiplicity_le_one a hQ hscale
  omega

/-- At terminal depth the local pair count is exactly the number of
hits (no diagonal multiplicity correction in the fine separation regime). -/
theorem BD_terminal_local_collision {h m Q c : ℕ} (hh : h ≤ m)
    (w : Word h) (hQ : 0 < Q) (hscale : 8*c*Q^2 < 3^m) :
    collisionCount hh (le_rfl : m ≤ m) (hitMultiplicity Q c) w =
      prefixMass hh (hitMultiplicity Q c) w := by
  unfold collisionCount
  simp only [BD_prefix_terminal]
  unfold prefixMass
  exact BD_terminal_collision _ _ (fun a _ => BD_hit_multiplicity_binary a hQ hscale)

/-- A2 exact selector: keep everything except the coprimality test. -/
def rawHitPairs {m : ℕ} (Q c : ℕ) (a : Word m) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Ico Q (2*Q)).product (Finset.range (2*Q+1))).filter
    (fun qp => qp.2 ≤ qp.1 ∧
      |(qp.1:ℤ)*(ternaryNumerator a:ℤ)-(3:ℤ)^m*(qp.2:ℤ)| ≤ (c:ℤ)*(qp.1:ℤ))

theorem BD_hitPairs_filter_raw {m : ℕ} (Q c : ℕ) (a : Word m) :
    hitPairs Q c a = (rawHitPairs Q c a).filter (fun qp => Nat.Coprime qp.2 qp.1) := by
  classical
  ext qp
  simp only [hitPairs,rawHitPairs,Finset.mem_filter]
  tauto

/-- Literal hit count as a finite Möbius-weighted sum. This is the
unconditional arithmetic attachment to the native divisor selector. -/
theorem BD_hit_mobius_exact {m : ℕ} (Q c : ℕ) (a : Word m) :
    (hitMultiplicity Q c a:ℤ) =
      ∑ qp ∈ rawHitPairs Q c a,
        ∑ d ∈ (Nat.gcd qp.2 qp.1).divisors, ArithmeticFunction.moebius d := by
  classical
  have he (qp : ℕ × ℕ) :
      (∑ d ∈ (Nat.gcd qp.2 qp.1).divisors, ArithmeticFunction.moebius d) =
        if Nat.Coprime qp.2 qp.1 then (1:ℤ) else 0 := by
    rw [BD_mobius_divisor_sum]
    by_cases h : Nat.Coprime qp.2 qp.1
    · have h' : Nat.gcd qp.2 qp.1 = 1 := h
      rw [h',if_pos h]
      simp
    · have h' : Nat.gcd qp.2 qp.1 ≠ 1 := h
      rw [if_neg h,ArithmeticFunction.one_apply_ne h']
  unfold hitMultiplicity
  rw [BD_hitPairs_filter_raw]
  simp_rw [he]
  rw [← Finset.sum_filter]
  simp

/-- Under the binary-hit criterion, the terminal term of WX-B3 forces
a necessary arithmetic occupancy lower bound. This is an implication
from the still-open estimate, not a proof of the estimate. -/
theorem BD_terminal_occupancy_necessary {h m Q c : ℕ} (hh : h ≤ m)
    (w : Word h) (u K : ℝ) (hQ : 0 < Q) (hscale : 8*c*Q^2 < 3^m)
    (hLocal : LocalCollisionEstimate hh (hitMultiplicity Q c) w u K) :
    (3:ℝ)^(u*((m-h:ℕ):ℝ)) ≤ K*(prefixMass hh (hitMultiplicity Q c) w:ℝ) := by
  classical
  have hpos : (0:ℝ) < (prefixMass hh (hitMultiplicity Q c) w:ℝ) := by
    exact_mod_cast hLocal.1
  have hsingle := Finset.single_le_sum
    (f := fun k => (3:ℝ)^(u*((k-h:ℕ):ℝ)) *
      (collisionAt (m := m) (hitMultiplicity Q c) w k:ℝ))
    (fun k _ => mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ)≤3) _)
      (Nat.cast_nonneg (collisionAt (m := m) (hitMultiplicity Q c) w k)))
    (Finset.mem_Icc.mpr ⟨hh,le_rfl⟩)
  have he : collisionAt (m := m) (hitMultiplicity Q c) w m =
      prefixMass hh (hitMultiplicity Q c) w := by
    unfold collisionAt
    rw [dif_pos hh,dif_pos (le_rfl : m ≤ m)]
    exact BD_terminal_local_collision hh w hQ hscale
  rw [he] at hsingle
  have hh' := hsingle.trans hLocal.2
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  calc
    _ ≤ K*(prefixMass hh (hitMultiplicity Q c) w:ℝ)^2 := hh'
    _ = _ := by ring

#print axioms BD_reduced_cross_injective
#print axioms BD_hit_multiplicity_le_one
#print axioms BD_terminal_local_collision
#print axioms BD_hit_mobius_exact
#print axioms BD_terminal_occupancy_necessary

end
end BugeaudDurand.ArithmeticReduction
