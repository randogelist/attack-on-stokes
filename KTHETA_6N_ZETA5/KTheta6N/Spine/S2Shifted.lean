import KTheta6N.Spine.SmallAssembly

/-!
Candidate decomposition of the small-prime shifted node bound. A bound on
the original pulled rational function and the signed residues gives the
polynomial-part bound. The original-value estimate remains explicit.
No Lean compiler has checked these declarations.
-/

open Polynomial Finset
open scoped BigOperators

namespace KTheta.SmallStep2.Shifted

noncomputable section

def shiftedNode (n m : ℕ) : ℕ := 8*n+1+m

/-- Any binomial coefficient with top below the frozen cutoff has
reciprocal valuation bounded by the frozen logarithmic loss. -/
theorem binomial_reciprocal (n p N k : ℕ) [Fact p.Prime]
    (hk : k ≤ N) (hN : N ≤ 34*n+2) :
    Apery.VG p (((N.choose k : ℕ) : ℚ)⁻¹)
      (-(Nat.log p (34*n+2) : ℚ)) := by
  have hp : p.Prime := Fact.out
  have hv : padicValNat p (N.choose k) ≤ Nat.log p N := by
    rw [← Nat.factorization_def _ hp]
    exact Nat.factorization_choose_le_log
  have hv' : padicValNat p (N.choose k) ≤ Nat.log p (34*n+2) :=
    hv.trans (Nat.log_mono_right hN)
  have hne : ((N.choose k : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_ne_zero hk)
  apply Apery.VG.inv hne
  rw [padicValRat.of_nat]
  exact_mod_cast hv'

/-- Exact factorial/binomial form of the shifted denominator. This
proposition remains to be proved for the actual signed pole product. -/
def ShiftedDenominatorIdentity (n m : ℕ) : Prop :=
  (Apery.piPl (Apery.PlK (8*n))).eval ((shiftedNode n m : ℕ) : ℚ) =
    ((Nat.factorial (8*n) : ℚ)^2) *
      (((shiftedNode n m - 1).choose (8*n) : ℕ) : ℚ) *
      (((shiftedNode n m + 8*n).choose (8*n) : ℕ) : ℚ)

/-- The shifted raw value has the required depth if the actual denominator
identity and normalized-numerator integrality are supplied. -/
theorem raw_value_of_binomial_denominator (n p m : ℕ) [Fact p.Prime]
    (i j : Fin (6*n)) (hm : m ≤ 18*n+1)
    (hden : ShiftedDenominatorIdentity n m)
    (hW : Apery.VG p
      (SmallFocus.Residues.normalizedPullback n i j (shiftedNode n m)) 0) :
    Apery.VG p
      ((Apery.pull (8*n) (Phase5Small.entryNumerator n i j)).eval
        ((shiftedNode n m : ℕ) : ℚ) /
       (Apery.piPl (Apery.PlK (8*n))).eval ((shiftedNode n m : ℕ) : ℚ))
      (-(2 * (Nat.log p (34*n+2) : ℚ))) := by
  have hk1 : 8*n ≤ shiftedNode n m - 1 := by simp only [shiftedNode]; omega
  have hk2 : 8*n ≤ shiftedNode n m + 8*n := by omega
  have hN1 : shiftedNode n m - 1 ≤ 34*n+2 := by simp only [shiftedNode]; omega
  have hN2 : shiftedNode n m + 8*n ≤ 34*n+2 := by simp only [shiftedNode]; omega
  have h1 := binomial_reciprocal n p (shiftedNode n m - 1) (8*n) hk1 hN1
  have h2 := binomial_reciprocal n p (shiftedNode n m + 8*n) (8*n) hk2 hN2
  have hfac : ((Nat.factorial (8*n) : ℚ)^2) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero (8*n))
  have hc1 : ((((shiftedNode n m - 1).choose (8*n) : ℕ) : ℚ)) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hk1
  have hc2 : ((((shiftedNode n m + 8*n).choose (8*n) : ℕ) : ℚ)) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hk2
  have heq : (Apery.pull (8*n) (Phase5Small.entryNumerator n i j)).eval
        ((shiftedNode n m : ℕ) : ℚ) /
        (Apery.piPl (Apery.PlK (8*n))).eval ((shiftedNode n m : ℕ) : ℚ) =
      SmallFocus.Residues.normalizedPullback n i j (shiftedNode n m) *
        ((((shiftedNode n m - 1).choose (8*n) : ℕ) : ℚ)⁻¹) *
        ((((shiftedNode n m + 8*n).choose (8*n) : ℕ) : ℚ)⁻¹) := by
    rw [hden]
    unfold SmallFocus.Residues.normalizedPullback
    field_simp
  rw [heq]
  have h := (hW.mul h1).mul h2
  convert h using 1 <;> ring

/-- Every shifted node is separated from every signed pole by an integer
between 1 and the frozen logarithmic cutoff. -/
theorem inverse_pole_separation (n p m : ℕ) [Fact p.Prime]
    (hm : m ≤ 18*n+1) (r : ℤ) (hr : r ∈ Apery.PlK (8*n)) :
    Apery.VG p (((shiftedNode n m : ℕ) : ℚ) - (r : ℚ))⁻¹
      (-(Nat.log p (34*n+2) : ℚ)) := by
  rw [Apery.PlK, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hr
  rcases hr with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · have ha' := Finset.mem_Icc.mp ha
    have hle : a ≤ shiftedNode n m := by simp only [shiftedNode]; omega
    have hpos : 1 ≤ shiftedNode n m - a := by simp only [shiftedNode]; omega
    have hbound : shiftedNode n m - a ≤ 34*n+2 := by simp only [shiftedNode]; omega
    have hv := Apery.VG.inv_nat (p := p) hpos hbound
    have he : (((shiftedNode n m : ℕ) : ℚ) - ((a : ℤ) : ℚ)) =
        (((shiftedNode n m - a : ℕ) : ℚ)) := by
      simp only [Int.cast_natCast, Nat.cast_sub hle]
    simpa only [he] using hv
  · have ha' := Finset.mem_Icc.mp ha
    have hpos : 1 ≤ shiftedNode n m + a := by simp only [shiftedNode]; omega
    have hbound : shiftedNode n m + a ≤ 34*n+2 := by simp only [shiftedNode]; omega
    have hv := Apery.VG.inv_nat (p := p) hpos hbound
    have he : (((shiftedNode n m : ℕ) : ℚ) - (-(a : ℤ) : ℤ)) =
        (((shiftedNode n m + a : ℕ) : ℚ)) := by
      push_cast
      ring
    simpa only [he] using hv

/-- Evaluation of the already-audited partial fraction identity away from
all poles. -/
theorem polyPart_eval_of_separated (A : ℚ[X]) (Pl : Finset ℤ) (x : ℚ)
    (hsep : ∀ r ∈ Pl, x - (r : ℚ) ≠ 0) :
    (Apery.polyPart A Pl).eval x =
      A.eval x / (Apery.piPl Pl).eval x -
        ∑ r ∈ Pl, Apery.resP A Pl r * (x - (r : ℚ))⁻¹ := by
  classical
  let f : ℤ → ℚ := fun r => x - (r : ℚ)
  have hp : ∏ r ∈ Pl, f r ≠ 0 := Finset.prod_ne_zero_iff.mpr hsep
  have hpval : (Apery.piPl Pl).eval x = ∏ r ∈ Pl, f r := by
    simp only [Apery.piPl, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, f]
  have hsum : (∑ r ∈ Pl, Apery.resP A Pl r * ∏ s ∈ Pl.erase r, f s) =
      (∑ r ∈ Pl, Apery.resP A Pl r * (f r)⁻¹) * ∏ s ∈ Pl, f s := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r hr
    have he := Finset.mul_prod_erase Pl f hr
    have hne := hsep r hr
    dsimp only [f] at he hne ⊢
    rw [← he]
    field_simp
  have heval := congrArg (fun Q : ℚ[X] => Q.eval x) (Apery.partial_fractionsP A Pl)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X] at heval
  change A.eval x = (Apery.polyPart A Pl).eval x * (Apery.piPl Pl).eval x +
    ∑ r ∈ Pl, Apery.resP A Pl r * ∏ s ∈ Pl.erase r, f s at heval
  rw [hpval, hsum] at heval
  rw [hpval]
  apply (eq_sub_iff_add_eq).2
  apply (eq_div_iff hp).2
  dsimp only [f] at heval ⊢
  nlinarith [heval]

/-- At the paper's shifted nodes, the polynomial-part loss is controlled
by original rational-function values and by the signed residue bounds. -/
theorem shifted_values_of_raw_and_residues (n p : ℕ) [Fact p.Prime]
    (i j : Fin (6*n))
    (hraw : ∀ m ≤ 18*n+1, Apery.VG p
      ((Apery.pull (8*n) (Phase5Small.entryNumerator n i j)).eval
        ((shiftedNode n m : ℕ) : ℚ) /
       (Apery.piPl (Apery.PlK (8*n))).eval ((shiftedNode n m : ℕ) : ℚ))
      (-(2 * (Nat.log p (34*n+2) : ℚ))))
    (hres : ∀ r ∈ Apery.PlK (8*n), Apery.VG p
      (Apery.resP (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
        (Apery.PlK (8*n)) r) (-(Nat.log p (34*n+2) : ℚ))) :
    ∀ m ≤ 18*n+1, Apery.VG p
      ((SmallFocus.PolynomialPart.concretePart n i j).eval (((8*n+1 : ℕ) : ℚ) + m))
      (-(2 * (Nat.log p (34*n+2) : ℚ))) := by
  intro m hm
  have hsep : ∀ r ∈ Apery.PlK (8*n),
      ((shiftedNode n m : ℕ) : ℚ) - (r : ℚ) ≠ 0 := by
    intro r hr
    have hb := Phase2Small.signed_pole_bounds n r hr
    have hgt : (r : ℚ) < ((shiftedNode n m : ℕ) : ℚ) := by
      have hz : r < (shiftedNode n m : ℤ) := by simp only [shiftedNode]; omega
      exact_mod_cast hz
    exact sub_ne_zero.mpr (ne_of_gt hgt)
  have hsum : Apery.VG p
      (∑ r ∈ Apery.PlK (8*n),
        Apery.resP (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
          (Apery.PlK (8*n)) r *
          (((shiftedNode n m : ℕ) : ℚ) - (r : ℚ))⁻¹)
      (-(2 * (Nat.log p (34*n+2) : ℚ))) := by
    apply Apery.VG.sum
    intro r hr
    have h := (hres r hr).mul (inverse_pole_separation n p m hm r hr)
    convert h using 1 <;> ring
  have heval := polyPart_eval_of_separated
    (Apery.pull (8*n) (Phase5Small.entryNumerator n i j)) (Apery.PlK (8*n))
    (((shiftedNode n m : ℕ) : ℚ)) hsep
  have h := (hraw m hm).sub hsum
  rw [← heval] at h
  have hnode : (((shiftedNode n m : ℕ) : ℚ)) = (((8*n+1 : ℕ) : ℚ) + m) := by
    simp only [shiftedNode, Nat.cast_add]
  simpa only [SmallFocus.PolynomialPart.concretePart, hnode] using h

end
end KTheta.SmallStep2.Shifted
