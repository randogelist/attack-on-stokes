import KTheta6N.Spine.P6Tail
import KTheta6N.Spine.KThetaStage2Middle

/-!
Candidate actual tail-residue depth.  This file has not been run through
Lean.  It bounds each residue denominator by at most one p-collision; the
cofactor factorization, paired-residue sum and Bernoulli polynomial part are
still separate obligations for the full tail coefficient theorem.
-/

namespace KTheta.Phase7Tail

open Polynomial Finset
open scoped BigOperators
noncomputable section

/-- A positive natural below p cannot be divisible by p. -/
theorem not_dvd_of_pos_lt (p d : ℕ) (hd0 : 0 < d) (hdp : d < p) :
    ¬ p ∣ d := by
  intro h
  have hle := Nat.le_of_dvd hd0 h
  omega

/-- In the range 0 < a+b < 2p, the only positive multiple of p is p. -/
theorem dvd_sum_iff_eq (p a b : ℕ) (hp : 0 < p)
    (hab0 : 0 < a+b) (hab2 : a+b < 2*p) :
    p ∣ a+b ↔ a+b=p := by
  constructor
  · intro hd
    obtain ⟨k, hk⟩ := hd
    have hk0 : 0 < k := by
      by_contra h
      have hkz : k = 0 := by omega
      simp [hkz] at hk
      omega
    have hk2 : k < 2 := by
      by_contra h
      have hm : p*2 ≤ p*k := Nat.mul_le_mul_left p (by omega : 2 ≤ k)
      omega
    have hk1 : k=1 := by omega
    simpa [hk1] using hk
  · intro h
    rw [h]

/-- For two distinct positive retained indices below p, the node charge is
one exactly for the complementary pair, and otherwise zero. -/
theorem tail_nodeCharge_eq (p a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hap : a < p) (hbp : b < p) (hne : a ≠ b) :
    Middle.nodeCharge p a b = if a+b=p then 1 else 0 := by
  have hdiv : p ∣ a+b ↔ a+b=p :=
    dvd_sum_iff_eq p a b (by omega) (by omega) (by omega)
  by_cases hab : a < b
  · have hd : ¬ p ∣ b-a := not_dvd_of_pos_lt p (b-a) (by omega) (by omega)
    simp [Middle.nodeCharge, Middle.digit, hab, hd, hdiv]
  · have hd : ¬ p ∣ a-b := not_dvd_of_pos_lt p (a-b) (by omega) (by omega)
    simp [Middle.nodeCharge, Middle.digit, hab, hd, hdiv]

/-- Every retained tail pole has denominator valuation at most one. -/
theorem residueDen_tail_le_one (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 12*n < p) (ha : a ∈ Family.poles n) :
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
      rw [tail_nodeCharge_eq p a b ha0 (by omega) hap (by omega) hne]
      have he : a+b=p ↔ b=p-a := by omega
      simp only [he, le_refl]
    _ ≤ 1 := by
      by_cases hm : p-a ∈ (Family.poles n).erase a <;> simp [hm]

/-- Every actual retained residue has valuation at least -1 in the tail.
This removes the individual-residue-depth assumptions from the audited
pair theorem, but it does not assert integrality of the paired sum. -/
theorem residue_tail_depth (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 12*n < p) (ha : a ∈ Family.poles n) :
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

end
end KTheta.Phase7Tail
