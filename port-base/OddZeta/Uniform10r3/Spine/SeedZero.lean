import OddZeta.Uniform10r3.Spine.Reflections

/-! Exclusion at the Pearson seed. Reflection of the quotient suffices,
so no change of basis for the invariant polynomials is needed. -/
noncomputable section
namespace UniformOddZeta
open Polynomial

private theorem seed_invariant_quotient (m : ℕ) (hm : 0 < m) (D : Poly)
    (hD : D.comp (-X - 1) = D) :
    ∃ S : Poly, D - Polynomial.C (D.eval (m : ℝ)) =
        ((X - Polynomial.C (m : ℝ)) * (X + Polynomial.C ((m : ℝ) + 1))) * S ∧
        S.comp (-X - 1) = S := by
  have he : D.eval (-(m : ℝ) - 1) = D.eval (m : ℝ) := by
    simpa only [eval_comp, eval_sub, eval_neg, eval_X, eval_one] using
      congrArg (fun Q : Poly => Q.eval (m : ℝ)) hD
  have hd : X - Polynomial.C (m : ℝ) ∣ D - Polynomial.C (D.eval (m : ℝ)) :=
    Polynomial.X_sub_C_dvd_sub_C_eval
  obtain ⟨R, hR⟩ := hd
  have hroot : R.eval (-(m : ℝ) - 1) = 0 := by
    have hz := congrArg (fun Q : Poly => Q.eval (-(m : ℝ) - 1)) hR
    simp only [eval_sub, eval_C, eval_mul, eval_X, he, sub_self] at hz
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    exact (mul_eq_zero.mp hz.symm).resolve_left (by linarith)
  have heq : X - Polynomial.C (-(m : ℝ) - 1) =
      X + Polynomial.C ((m : ℝ) + 1) := by
    rw [show -(m : ℝ) - 1 = -((m : ℝ) + 1) by ring, map_neg, sub_neg_eq_add]
  have hd' : X + Polynomial.C ((m : ℝ) + 1) ∣ R := by
    rw [← heq]
    exact Polynomial.dvd_iff_isRoot.mpr hroot
  obtain ⟨S, hS⟩ := hd'
  let F : Poly := (X - Polynomial.C (m : ℝ)) * (X + Polynomial.C ((m : ℝ) + 1))
  have hs : D - Polynomial.C (D.eval (m : ℝ)) = F * S := by
    rw [hR, hS, ← mul_assoc]
  have hf : F ≠ 0 := by
    dsimp only [F]
    rw [← heq]
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have hflip : F.comp (-X - 1) = F := by
    simp only [F, mul_comp, sub_comp, add_comp, X_comp, C_comp, one_comp, map_add, map_one]
    ring
  refine ⟨S, hs, mul_left_cancel₀ hf ?_⟩
  have ht := congrArg (fun Q : Poly => Q.comp (-X - 1)) hs
  simp only [sub_comp, C_comp, hD, mul_comp, hflip] at ht
  exact ht.symm.trans hs

private theorem seed_factor (r m : ℕ) (hr : Odd r) :
    seedA r m = seedB r m *
      ((X - Polynomial.C (m : ℝ)) * (X + Polynomial.C ((m : ℝ) + 1))) := by
  have hr' : 1 ≤ r := by obtain ⟨j, hj⟩ := hr; omega
  have hpw (U : Poly) : U ^ (r - 1) * U = U ^ r := by
    rw [← pow_succ, Nat.sub_add_cancel hr']
  unfold seedA seedB
  rw [pow_succ (X - Polynomial.C (m : ℝ)) r,
    ← hpw (X + Polynomial.C ((m : ℝ) + 1))]
  ring

/-- Strip the factor at m, then pair the residual annihilator with its
reflection. Its nonzero value at m forces the seed functional to vanish on B. -/
theorem seed_zero (L : DualP) (r m : ℕ) (hr : Odd r) (hm : 0 < m)
    (ha : Tests L (seedA r m)) (P : Poly) (hp : P ≠ 0) (hk : KillsP L P)
    (hord : P.rootMultiplicity (m : ℝ) ≤ r)
    (hne : P.eval (-(m : ℝ) - 1) ≠ 0) : L (seedB r m) = 0 := by
  obtain ⟨R, hR, hnd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hp (m : ℝ)
  have hrm : R.eval (m : ℝ) ≠ 0 := fun h => hnd (Polynomial.dvd_iff_isRoot.mpr h)
  have hrn : R.eval (-(m : ℝ) - 1) ≠ 0 := by
    intro h
    apply hne
    rw [hR, eval_mul, h, mul_zero]
  let D : Poly := R * R.comp (-X - 1)
  have hv : D.eval (m : ℝ) ≠ 0 := by
    simp only [D, eval_mul, eval_comp, eval_sub, eval_neg, eval_X, eval_one]
    exact mul_ne_zero hrm hrn
  have hD : D.comp (-X - 1) = D := by
    have hi : ((-X - 1 : Poly).comp (-X - 1)) = X := by
      rw [sub_comp, neg_comp, X_comp, one_comp]
      ring
    dsimp only [D]
    rw [mul_comp, Polynomial.comp_assoc, hi, comp_X, mul_comm]
  have hd : P ∣ seedB r m * D := by
    obtain ⟨W, hW⟩ := pow_dvd_pow (X - Polynomial.C (m : ℝ)) hord
    refine ⟨X * W * (X + Polynomial.C ((m : ℝ) + 1)) ^ (r - 1) *
      R.comp (-X - 1), ?_⟩
    unfold seedB
    rw [hR, hW]
    dsimp only [D]
    ring
  obtain ⟨Q, hQ⟩ := hd
  have hkill : L (seedB r m * D) = 0 := by rw [hQ]; exact hk Q
  obtain ⟨S, hS, hs⟩ := seed_invariant_quotient m hm D hD
  have hz : L (seedB r m * (D - Polynomial.C (D.eval (m : ℝ)))) = 0 := by
    rw [hS, ← mul_assoc, ← seed_factor r m hr]
    have ht := test_flip L (seedA r m) ha S
    rw [hs] at ht
    linarith only [ht]
  rw [mul_sub, map_sub, hkill, mul_comm (seedB r m) (Polynomial.C _),
    ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul] at hz
  exact (mul_eq_zero.mp (show D.eval (m : ℝ) * L (seedB r m) = 0 by
    linarith only [hz])).resolve_left hv

end UniformOddZeta
