import KTheta6N.Spine.P9Tail
import KTheta6N.Spine.P3Tail
import KTheta6N.Spine.P2High

/-!
Candidate tail-prime singleton estimates.  These declarations have not been
compiled or axiom-audited.  They treat unpaired retained poles and, in
particular, the entire range p > 16n.  The collision strip and the
polynomial part remain separate from the global tail coefficient theorem.
-/

namespace KTheta.TailFrontier

open Polynomial Finset
open scoped BigOperators
noncomputable section

/-- If the complementary index is absent, the retained residue denominator
has zero p-adic valuation. -/
theorem residueDen_unit_of_no_complement (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 12*n < p) (ha : a ∈ Family.poles n)
    (hnot : p-a ∉ Family.poles n) :
    padicValRat p (Middle.residueDen n a) = 0 := by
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
  apply Finset.sum_eq_zero
  intro b hb
  have hbmem := (Finset.mem_erase.mp hb).2
  have hb' := Finset.mem_Icc.mp hbmem
  have hne : a ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
  rw [Phase7Tail.tail_nodeCharge_eq p a b ha0 (by omega) hap (by omega) hne]
  have hnob : b ≠ p-a := by
    intro he
    exact hnot (he ▸ hbmem)
  simp only [if_neg (show a+b ≠ p by omega)]

/-- An unpaired retained residue is individually p-integral. -/
theorem residue_integral_of_no_complement (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 12*n < p) (ha : a ∈ Family.poles n)
    (hnot : p-a ∉ Family.poles n) :
    Apery.VG p (Family.residue n a) 0 := by
  have hden : Middle.residueDen n a ≠ 0 := Middle.residueDen_ne_zero n a
  have hdenval := residueDen_unit_of_no_complement n p a hn hp ha hnot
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
    simp only [sub_zero]
    exact_mod_cast hv

/-- Every unpaired moment-pole contribution is p-integral. -/
theorem singleton_moment_integral (n p a k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 12*n < p) (ha : a ∈ Family.poles n)
    (hnot : p-a ∉ Family.poles n) :
    Apery.GV p (C (Family.residue n a * Family.node a ^ k) * Apery.poleValue a) 0 := by
  have ha' := Finset.mem_Icc.mp ha
  have hr := residue_integral_of_no_complement n p a hn hp ha hnot
  have hnode : Apery.VG p (Family.node a ^ k) 0 :=
    Phase5Tail.node_power_integral p a k
  have hw : Apery.VG p (Family.residue n a * Family.node a ^ k) 0 := by
    simpa using hr.mul hnode
  have hpole := P3Tail.pole_value_integral n p a hn hp (by omega) ha'.2
  simpa using Apery.GV.C_mul hw hpole

/-- Summing all unpaired retained indices is integral throughout the full
tail range, including the possible collision strip. -/
theorem singleton_sum_integral (n p k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 12*n < p) :
    Apery.GV p
      (∑ a ∈ (Family.poles n).filter (fun a => p-a ∉ Family.poles n),
        C (Family.residue n a * Family.node a ^ k) * Apery.poleValue a) 0 := by
  classical
  apply Apery.GV.sum
  intro a ha
  have ha' := Finset.mem_filter.mp ha
  exact singleton_moment_integral n p a k hn hp ha'.1 ha'.2

/-- Beyond the diameter of the retained pole interval, there is no
complementary pole. -/
theorem no_complement_beyond_diameter (n p a : ℕ)
    (hp : 16*n < p) (ha : a ∈ Family.poles n) :
    p-a ∉ Family.poles n := by
  intro hb
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  omega

/-- Thus the full finite sum of retained pole contributions is integral for
every prime beyond 16n, before the polynomial part is added. -/
theorem retained_sum_integral_beyond_diameter (n p k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 16*n < p) :
    Apery.GV p (∑ a ∈ Family.poles n,
      C (Family.residue n a * Family.node a ^ k) * Apery.poleValue a) 0 := by
  apply Apery.GV.sum
  intro a ha
  exact singleton_moment_integral n p a k hn (by omega) ha
    (no_complement_beyond_diameter n p a hp ha)

/-- Exact decomposition of a frozen pencil entry into the polynomial moment
and the retained pole contributions. -/
theorem pencil_split (n : ℕ) (i j : Fin (6*n)) :
    Family.pencil n i j =
      C (Family.polyMoment (Family.quotient n (i.val+j.val))) +
      ∑ a ∈ Family.poles n,
        C (Family.residue n a * Family.node a ^ (i.val+j.val)) *
          Apery.poleValue a := by
  classical
  have hpole (a : ℕ) :
      C (Family.residue n a * Family.node a ^ (i.val+j.val)) * Apery.poleValue a =
        X * C (Family.residue n a * Family.node a ^ (i.val+j.val) * (a : ℚ)^4) +
          C (Family.residue n a * Family.node a ^ (i.val+j.val) * Family.poleConst a) := by
    simp only [CustomHigh.poleValue_eq, C_mul, mul_add]
    ring
  change X * C (Family.slopeMoment n (i.val+j.val)) +
    C (Family.constMoment n (i.val+j.val)) = _
  simp_rw [hpole]
  simp only [Family.slopeMoment, Family.constMoment, C_add, map_sum,
    Finset.sum_add_distrib, Finset.mul_sum]
  ring

/-- In the collision-free region, the only remaining input for each pencil
entry is integrality of its polynomial moment. -/
theorem pencil_integral_beyond_diameter (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 16*n < p)
    (hpoly : ∀ k ≤ 12*n, Apery.VG p (Family.polyMoment (Family.quotient n k)) 0)
    (i j : Fin (6*n)) : Apery.GV p (Family.pencil n i j) 0 := by
  rw [pencil_split]
  apply (Apery.GV.C (hpoly (i.val+j.val) (by have hi := i.isLt; have hj := j.isLt; omega))).add
  exact retained_sum_integral_beyond_diameter n p (i.val+j.val) hn hp

/-- Determinant and scale turn the collision-free pencil estimate into a
coefficient bound. The Bernoulli polynomial-moment bound remains explicit. -/
theorem coefficients_beyond_diameter (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 16*n < p)
    (hpoly : ∀ k ≤ 12*n, Apery.VG p (Family.polyMoment (Family.quotient n k)) 0)
    (m : ℕ) : (Family.F n).coeff m = 0 ∨
      0 ≤ padicValRat p ((Family.F n).coeff m) := by
  have hdelta : Apery.GV p (Family.delta n) 0 :=
    P2High.delta_integral_of_pencil n p (pencil_integral_beyond_diameter n p hn hp hpoly)
  have hsig : Normalization.Profile.sigma n p = 0 :=
    Normalization.Profile.frozen_sigma_after_twelve n p (by omega) (Fact.out : p.Prime) (by omega)
  have hf : Apery.GV p (Family.F n) 0 := by
    have h := P2High.F_gauss_of_delta n p 0 hdelta
    simpa only [hsig, add_zero, Int.cast_zero] using h
  rcases hf m with hzero | hbound
  · exact Or.inl hzero
  · right
    exact_mod_cast hbound

end
end KTheta.TailFrontier
