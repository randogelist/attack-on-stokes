import KTheta6N.Spine.KThetaThirdBandResidueDepth
import KTheta6N.Spine.KThetaHighRankOne

/-!
Actual protected-pole numerator and conditional residue bounds.  The
collision condition and denominator valuation are stated explicitly; these
lemmas do not supply a complete high-band budget.
-/

open Finset Polynomial
open scoped BigOperators
namespace KTheta.HighProtectedGeneral
noncomputable section

/-- Any concrete pole whose square is congruent to a row-root square has
four powers of numerator depth, independently of its prime band. -/
theorem numerator_depth_of_collision (n p a s : ℕ) [Fact p.Prime]
    (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (hdiv : (p : ℤ) ∣ (s : ℤ)^2 - (a : ℤ)^2) :
    Apery.VG p ((Family.D n ^ 4).eval (Family.node a)) 4 := by
  classical
  have hs : s ∈ Icc 1 n := Finset.mem_Icc.mpr ⟨hs1, hsn⟩
  have hnode : Apery.VG p (Family.node a) 0 := by
    simpa using Phase5Tail.node_power_integral p a 1
  have hf : Apery.VG p (Family.node a + (s : ℚ)^2) 1 := by
    have he : (((s : ℤ)^2 - (a : ℤ)^2 : ℤ) : ℚ) =
        Family.node a + (s : ℚ)^2 := by
      simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Family.node]
      ring
    rw [← he]
    exact Apery.VG_int_one (p := p) hdiv
  have hr : ∀ j ∈ (Icc 1 n).erase s,
      Apery.VG p (Family.node a + (j : ℚ)^2) 0 := by
    intro j hj
    have hj0 : Apery.VG p ((j : ℚ)^2) 0 := by
      simpa using (Apery.VG.natCast (p := p) j).pow 2
    exact hnode.add hj0
  have hrest : Apery.VG p
      (∏ j ∈ (Icc 1 n).erase s, (Family.node a + (j : ℚ)^2)) 0 := by
    simpa using (Apery.VG.prod (p := p) ((Icc 1 n).erase s)
      (r := fun _ => 0) hr)
  have hfactor : (Family.D n).eval (Family.node a) =
      (Family.node a + (s : ℚ)^2) *
        ∏ j ∈ (Icc 1 n).erase s, (Family.node a + (j : ℚ)^2) := by
    rw [NormMiddle.D_eq]
    simp only [Apery.D, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [← Finset.mul_prod_erase _ _ hs]
  have hD : Apery.VG p ((Family.D n).eval (Family.node a)) 1 := by
    rw [hfactor]
    simpa only [add_zero] using hf.mul hrest
  simpa only [Polynomial.eval_pow, Nat.cast_ofNat, mul_one] using hD.pow 4

/-- Collision for a positive offset from twice the prime. -/
theorem numerator_depth_two_prime_add (n p s : ℕ) [Fact p.Prime]
    (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    Apery.VG p ((Family.D n ^ 4).eval (Family.node (2*p+s))) 4 := by
  apply numerator_depth_of_collision n p (2*p+s) s hs1 hsn
  refine ⟨-4 * ((p : ℤ) + (s : ℤ)), ?_⟩
  push_cast
  ring

/-- Collision for a negative offset from twice the prime; the inequality
makes the natural subtraction exact before passing to integers. -/
theorem numerator_depth_two_prime_sub (n p s : ℕ) [Fact p.Prime]
    (hs1 : 1 ≤ s) (hsn : s ≤ n) (hs : s ≤ 2*p) :
    Apery.VG p ((Family.D n ^ 4).eval (Family.node (2*p-s))) 4 := by
  apply numerator_depth_of_collision n p (2*p-s) s hs1 hsn
  refine ⟨4 * ((s : ℤ) - (p : ℤ)), ?_⟩
  rw [Nat.cast_sub hs]
  push_cast
  ring

/-- A protected pole has residue depth at least four minus any verified
upper bound for the valuation of its actual denominator. -/
theorem residue_depth_of_collision_and_denominator (n p a s k : ℕ)
    [Fact p.Prime] (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (hdiv : (p : ℤ) ∣ (s : ℤ)^2 - (a : ℤ)^2)
    (hdenval : padicValRat p (Middle.residueDen n a) ≤ (k : ℤ)) :
    Apery.VG p (Family.residue n a) (4 - (k : ℚ)) := by
  have hnum := numerator_depth_of_collision n p a s hs1 hsn hdiv
  have hden : Middle.residueDen n a ≠ 0 := Middle.residueDen_ne_zero n a
  have he : Family.residue n a =
      (Family.D n ^ 4).eval (Family.node a) / Middle.residueDen n a := by
    simp [Family.residue, Middle.residueDen]
  rw [he]
  by_cases hz : (Family.D n ^ 4).eval (Family.node a) = 0
  · simp [hz, Apery.VG]
  · right
    have hv : (4 : ℤ) ≤ padicValRat p ((Family.D n ^ 4).eval (Family.node a)) := by
      exact_mod_cast (hnum.resolve_left hz)
    rw [padicValRat.div hz hden]
    have hh : (4 : ℤ) - (k : ℤ) ≤
        padicValRat p ((Family.D n ^ 4).eval (Family.node a)) -
          padicValRat p (Middle.residueDen n a) := by omega
    exact_mod_cast hh

/-- An arbitrary actual pole residue has depth at least the negative of
any verified denominator valuation bound. -/
theorem residue_depth_of_denominator (n p a k : ℕ) [Fact p.Prime]
    (hdenval : padicValRat p (Middle.residueDen n a) ≤ (k : ℤ)) :
    Apery.VG p (Family.residue n a) (-(k : ℚ)) := by
  have hnum : Apery.VG p ((Family.D n ^ 4).eval (Family.node a)) 0 :=
    Apery.VG.eval (Phase6Tail.numerator_gauss_integral p n)
      (by simpa using Phase5Tail.node_power_integral p a 1)
  have hden : Middle.residueDen n a ≠ 0 := Middle.residueDen_ne_zero n a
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
    have hh : -(k : ℤ) ≤
        padicValRat p ((Family.D n ^ 4).eval (Family.node a)) -
          padicValRat p (Middle.residueDen n a) := by omega
    exact_mod_cast hh

/-- In the zero residue class, the audited affine-factor estimate costs
one power; the remaining loss is the explicit denominator bound. -/
theorem zero_class_weight_depth_of_denominator (n p a k : ℕ)
    [Fact p.Prime] (hn : 2 ≤ n) (hp : 3*n < p)
    (ha : a ∈ Family.poles n) (hdiv : p ∣ a)
    (hdenval : padicValRat p (Middle.residueDen n a) ≤ (k : ℤ)) :
    Apery.GV p (HighRankOne.poleWeight n a) (-1 - (k : ℚ)) := by
  have ha' := Finset.mem_Icc.mp ha
  have hr := residue_depth_of_denominator n p a k hdenval
  have hv := CustomHigh.zeroClass_poleValue_depth n p a hn hp (by omega) ha'.2 hdiv
  have h := Apery.GV.C_mul hr hv
  have he : -(k : ℚ) + (-1) = -1 - (k : ℚ) := by ring
  rw [he] at h
  simpa only [HighRankOne.poleWeight] using h

/-- The actual affine pole weight inherits the numerator gain, with the
existing universal high-pole bound on the affine factor. -/
theorem pole_weight_depth_of_collision_and_denominator (n p a s k : ℕ)
    [Fact p.Prime] (hn : 2 ≤ n) (hp : 3*n < p)
    (ha : a ∈ Family.poles n) (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (hdiv : (p : ℤ) ∣ (s : ℤ)^2 - (a : ℤ)^2)
    (hdenval : padicValRat p (Middle.residueDen n a) ≤ (k : ℤ)) :
    Apery.GV p (HighRankOne.poleWeight n a) (-1 - (k : ℚ)) := by
  have ha' := Finset.mem_Icc.mp ha
  have hr := residue_depth_of_collision_and_denominator n p a s k hs1 hsn hdiv hdenval
  have hv := CustomHigh.poleValue_depth n p a hn hp (by omega) ha'.2
  have h := Apery.GV.C_mul hr hv
  have he : (4 - (k : ℚ)) + (-5) = -1 - (k : ℚ) := by ring
  rw [he] at h
  simpa only [HighRankOne.poleWeight] using h

end
end KTheta.HighProtectedGeneral
