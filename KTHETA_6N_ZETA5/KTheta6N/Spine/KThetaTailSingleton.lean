import KTheta6N.Spine.P9Tail

/-!
# Actual unpaired tail pole integrality

Candidate proof bodies for external Lean 4.33.0. No local Lean execution,
kernel audit, or unconditional tail theorem is claimed. They use the concrete
retained poles and the concrete normalized residue denominator. The global
pair/singleton partition and polynomial-moment bound are still separate.
-/

open Polynomial Finset
open scoped BigOperators

namespace KTheta.TailSingleton
noncomputable section

/-- Every factor of an unpaired retained pole denominator is a p-unit.
The condition is absence of the *actual* complementary retained pole,
not the stronger restriction p > 16n. -/
theorem inverse_residueDen_of_unpaired (n p a : ℕ) [Fact p.Prime]
    (hp : 12*n < p) (ha : a ∈ Family.poles n)
    (hnopair : p-a ∉ Family.poles n) :
    Apery.VG p (Middle.residueDen n a)⁻¹ 0 := by
  classical
  have ha' := Finset.mem_Icc.mp ha
  have ha0 : 0 < a := by omega
  have hap : a < p := by omega
  have hprod := Apery.VG.prod (p := p) ((Family.poles n).erase a)
    (f := fun b : ℕ => (Family.node a - Family.node b)⁻¹)
    (r := fun _ : ℕ => (0 : ℚ)) (by
      intro b hb
      have hb' := Finset.mem_erase.mp hb
      have hb'' := Finset.mem_Icc.mp hb'.2
      have hneq : a ≠ b := Ne.symm hb'.1
      have hnot : a+b ≠ p := by
        intro hab
        have heq : p-a=b := by omega
        apply hnopair
        rw [heq]
        exact hb'.2
      exact Phase9Tail.node_difference_unit p a b ha0 (by omega) hap
        (by omega) hneq hnot)
  simpa only [Middle.residueDen, Finset.prod_inv_distrib,
    Finset.sum_const_zero] using hprod

/-- The exact unpaired residue has nonnegative valuation. -/
theorem residue_integral_of_unpaired (n p a : ℕ) [Fact p.Prime]
    (hp : 12*n < p) (ha : a ∈ Family.poles n)
    (hnopair : p-a ∉ Family.poles n) :
    Apery.VG p (Family.residue n a) 0 := by
  have hnum : Apery.VG p ((Family.D n ^ 4).eval (Family.node a)) 0 :=
    Apery.VG.eval (Phase6Tail.numerator_gauss_integral p n)
      (by simpa using Phase5Tail.node_power_integral p a 1)
  have hden := inverse_residueDen_of_unpaired n p a hp ha hnopair
  have h := hnum.mul hden
  simpa only [Family.residue, Middle.residueDen, Polynomial.eval_pow,
    div_eq_mul_inv, zero_add] using h

/-- The full affine pole contribution of an unpaired index is integral.
Together with Phase9Tail.complementary_moment_pair this discharges the two
local cases; it does not itself provide their global partition. -/
theorem moment_integral_of_unpaired (n p a k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 12*n < p) (ha : a ∈ Family.poles n)
    (hnopair : p-a ∉ Family.poles n) :
    Apery.GV p
      (C (Family.residue n a * Family.node a ^ k) * Apery.poleValue a) 0 := by
  have ha' := Finset.mem_Icc.mp ha
  have hr := residue_integral_of_unpaired n p a hp ha hnopair
  have hw : Apery.VG p (Family.residue n a * Family.node a ^ k) 0 := by
    simpa only [zero_add] using hr.mul (Phase5Tail.node_power_integral p a k)
  simpa only [zero_add] using
    (Apery.GV.C_mul hw
      (P3Tail.pole_value_integral n p a hn hp (by omega) ha'.2))

end
end KTheta.TailSingleton
