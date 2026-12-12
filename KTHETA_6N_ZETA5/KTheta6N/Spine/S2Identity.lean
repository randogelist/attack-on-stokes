import KTheta6N.Spine.SmallResidues

/-!
The factorial/binomial portion of the residue formula.  The exact evaluation
of the derivative of the pole polynomial is kept as a separate, explicitly
stated finite-product input.  No local Lean execution was performed.
-/

open Polynomial Finset

namespace KTheta.SmallStep2.Identity

noncomputable section

/-- The binomial quotient is the corresponding ratio of factorials. -/
theorem binomial_ratio_factorial (K a : ℕ) (ha : a ≤ K) :
    (((2*K).choose (K+a) : ℕ) : ℚ) /
        (((2*K).choose K : ℕ) : ℚ) =
      ((K.factorial : ℚ)^2) /
        (((K+a).factorial : ℚ) * ((K-a).factorial : ℚ)) := by
  have h1n := Nat.choose_mul_factorial_mul_factorial
    (n := 2*K) (k := K+a) (by omega)
  have h2n := Nat.choose_mul_factorial_mul_factorial
    (n := 2*K) (k := K) (by omega)
  have hs1 : 2*K-(K+a) = K-a := by omega
  have hs2 : 2*K-K = K := by omega
  rw [hs1] at h1n
  rw [hs2] at h2n
  have h1 : (((2*K).choose (K+a) : ℕ) : ℚ) *
      ((K+a).factorial : ℚ) * ((K-a).factorial : ℚ) =
      ((2*K).factorial : ℚ) := by exact_mod_cast h1n
  have h2 : (((2*K).choose K : ℕ) : ℚ) *
      (K.factorial : ℚ)^2 = ((2*K).factorial : ℚ) := by
    have h2' : (((2*K).choose K : ℕ) : ℚ) *
        (K.factorial : ℚ) * (K.factorial : ℚ) =
        ((2*K).factorial : ℚ) := by exact_mod_cast h2n
    nlinarith [h2']
  have hc : (((2*K).choose K : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_ne_zero (show K ≤ 2*K by omega))
  have hfa : ((K+a).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (K+a)
  have hfb : ((K-a).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (K-a)
  field_simp [hc, hfa, hfb]
  nlinarith [h1, h2]

/-- Finite-product identity still required for the actual pole set. -/
def PoleDerivativeFormula (K : ℕ) : Prop :=
  ∀ a : ℕ, 1 ≤ a → a ≤ K →
    (derivative (Apery.piPl (Apery.PlK K))).eval (a : ℚ) =
      ((-1 : ℚ)^(K-a)) * ((K+a).factorial : ℚ) *
        ((K-a).factorial : ℚ) / (a : ℚ)

/-- The advertised actual-entry binomial residue identity follows from
the explicitly isolated finite pole-derivative evaluation. -/
theorem residue_identity_of_pole_derivative (n : ℕ)
    (hderiv : PoleDerivativeFormula (8*n)) (i j : Fin (6*n)) :
    SmallFocus.Residues.BinomialResidueIdentity n i j := by
  intro a ha ha8
  have ha1 : 1 ≤ a := by omega
  have hmem : (a : ℤ) ∈ Apery.PlK (8*n) := by
    unfold Apery.PlK
    exact Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨ha1, ha8⟩))
  have hden := hderiv a ha1 ha8
  have hfac : ((8*n).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (8*n)
  have hfact1 : ((8*n+a).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (8*n+a)
  have hfact2 : ((8*n-a).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (8*n-a)
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hs : ((-1 : ℚ)^(8*n-a)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hr := binomial_ratio_factorial (8*n) a ha8
  have hnum : 2*(8*n) = 16*n := by omega
  rw [hnum] at hr
  unfold Apery.resP SmallFocus.Residues.normalizedPullback
  rw [Apery.prod_erase_eq_derivative _ hmem]
  simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
  rw [hden]
  have hsign : ((-1 : ℤ)^(8*n-a) : ℚ) = (-1 : ℚ)^(8*n-a) := by
    push_cast
    rfl
  rw [hsign]
  simp only [mul_assoc]
  rw [show (((16*n).choose (8*n+a) : ℕ) : ℚ) *
      ((((16*n).choose (8*n) : ℕ) : ℚ)⁻¹) =
        (((8*n).factorial : ℚ)^2) /
          (((8*n+a).factorial : ℚ) * ((8*n-a).factorial : ℚ)) by
      simpa only [div_eq_mul_inv] using hr]
  rcases neg_one_pow_eq_or ℚ (8*n-a) with hneg | hpos
  · rw [hneg]
    field_simp [ha0, hfac, hfact1, hfact2] <;> ring
  · rw [hpos]
    field_simp [ha0, hfac, hfact1, hfact2] <;> ring

end
end KTheta.SmallStep2.Identity
