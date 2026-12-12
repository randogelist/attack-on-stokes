import OddZeta.Uniform10r3.Spine.Reflections

/-! Lifting finite odd solutions when one endpoint is raised by one.
First split multiplication by X² − b², then project the resulting functional
onto its odd part. The evaluations at b and −b adjust its value on A without
changing its restriction to multiples of X² − b². -/

noncomputable section
namespace UniformOddZeta

private theorem lift_sqFactor_ne (b : ℝ) : sqFactor b ≠ 0 := by
  intro he
  have hh := congrArg (fun P : Poly => P.coeff 2) he
  simp only [sqFactor, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_C, Polynomial.coeff_zero] at hh
  norm_num at hh

private def liftMult (b : ℝ) : Poly →ₗ[ℝ] Poly where
  toFun P := sqFactor b * P
  map_add' P Q := mul_add _ _ _
  map_smul' c P := by
    change sqFactor b * (c • P) = c • (sqFactor b * P)
    simp only [Polynomial.smul_eq_C_mul]
    rw [mul_left_comm]

private def liftReflect : Poly →ₗ[ℝ] Poly where
  toFun P := P.comp (-Polynomial.X)
  map_add' P Q := Polynomial.add_comp
  map_smul' c P := by
    change (c • P).comp (-Polynomial.X) = c • P.comp (-Polynomial.X)
    simp only [Polynomial.smul_eq_C_mul, Polynomial.C_mul_comp]

private theorem lift_odd_part (L : DualP) (b : ℝ) (ho : IsOddP L) :
    ∃ W : DualP, IsOddP W ∧ ∀ P : Poly, W (sqFactor b * P) = L P := by
  have hinj : Function.Injective (liftMult b) := by
    intro P Q h
    exact mul_left_cancel₀ (lift_sqFactor_ne b) (show sqFactor b * P = sqFactor b * Q from h)
  obtain ⟨F, hF⟩ := LinearMap.exists_leftInverse_of_injective (liftMult b)
    (LinearMap.ker_eq_bot.mpr hinj)
  let V := L.comp F
  have hv (P : Poly) : V (sqFactor b * P) = L P := by
    have hh : F (sqFactor b * P) = P :=
      congrArg (fun f : Poly →ₗ[ℝ] Poly => f P) hF
    change L (F (sqFactor b * P)) = L P
    rw [hh]
  let W : DualP := (1 / 2 : ℝ) • (V - V.comp liftReflect)
  have hw (P : Poly) :
      W P = (1 / 2 : ℝ) * (V P - V (P.comp (-Polynomial.X))) := by rfl
  refine ⟨W, ?_, ?_⟩
  · intro P
    rw [hw, hw P, Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp,
      neg_neg, Polynomial.comp_X]
    ring
  · intro P
    have hs : (sqFactor b).comp (-Polynomial.X) = sqFactor b := by
      unfold sqFactor
      rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.C_comp, neg_sq]
    rw [hw, Polynomial.mul_comp, hs, hv, hv, ho P]
    ring

private def liftDelta (b : ℝ) : DualP where
  toFun P := P.eval b - P.eval (-b)
  map_add' P Q := by
    simp only [Polynomial.eval_add]
    ring
  map_smul' c P := by
    change (c • P).eval b - (c • P).eval (-b) = c * (P.eval b - P.eval (-b))
    simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    ring

private theorem lift_delta_odd (b : ℝ) : IsOddP (liftDelta b) := by
  intro P
  change (P.comp (-Polynomial.X)).eval b - (P.comp (-Polynomial.X)).eval (-b) =
    -(P.eval b - P.eval (-b))
  simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_neg]
  ring

private theorem lift_delta_zero (b : ℝ) (P : Poly) : liftDelta b (sqFactor b * P) = 0 := by
  change (sqFactor b * P).eval b - (sqFactor b * P).eval (-b) = 0
  simp [sqFactor, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, neg_sq]

/-- Pull a test back along the lowering map after removing its value at
the exceptional evaluation point. -/
private theorem lift_test_reduce (L U : DualP) (A A' : Poly) (b : ℝ)
    (ha : Tests L A') (hUA : U A = 0)
    (hl : ∀ P : Poly, U (sqFactor b * P) = L P)
    (he : sqFactor b * A' =
      A * ((Polynomial.X + Polynomial.C (1/2:ℝ))^2 - Polynomial.C ((b-1/2)^2))) :
    Tests U A := by
  intro H
  let c : ℝ := (b - 1 / 2) ^ 2
  let T : Poly := (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ 2
  have hd : Polynomial.X - Polynomial.C c ∣ H - Polynomial.C (H.eval c) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    change (H - Polynomial.C (H.eval c)).eval c = 0
    rw [Polynomial.eval_sub, Polynomial.eval_C, sub_self]
  obtain ⟨Q, hQ⟩ := hd
  have hcomp : H.comp T - Polynomial.C (H.eval c) =
      (T - Polynomial.C c) * Q.comp T := by
    simpa only [Polynomial.sub_comp, Polynomial.C_comp, Polynomial.mul_comp,
      Polynomial.X_comp] using congrArg (fun P : Poly => P.comp T) hQ
  have he' : sqFactor b * A' = A * (T - Polynomial.C c) := he
  have eq : A * H.comp T =
      sqFactor b * (A' * Q.comp T) + Polynomial.C (H.eval c) * A := by
    calc
      _ = A * (H.comp T - Polynomial.C (H.eval c)) + Polynomial.C (H.eval c) * A := by
        ring
      _ = _ := by rw [hcomp, ← mul_assoc A, ← he', mul_assoc (sqFactor b)]
  change U (A * H.comp T) = 0
  have hzero : L (A' * Q.comp T) = 0 := ha Q
  rw [eq, map_add, hl, hzero, ← Polynomial.smul_eq_C_mul, map_smul, hUA, smul_zero, zero_add]

theorem lift_tests (L : DualP) (A A' : Poly) (b : ℝ) (ho : IsOddP L)
    (hf : FiniteP L) (ha : Tests L A') (hA : A.eval b = 0) (hn : A.eval (-b) ≠ 0)
    (he : sqFactor b * A' = A * ((Polynomial.X + Polynomial.C (1/2:ℝ))^2 -
      Polynomial.C ((b-1/2)^2))) :
    ∃ U : DualP, IsOddP U ∧ FiniteP U ∧ Tests U A ∧
      ∀ P : Poly, U (sqFactor b * P) = L P := by
  obtain ⟨W, hw, hwl⟩ := lift_odd_part L b ho
  let U : DualP := W + (W A / A.eval (-b)) • liftDelta b
  have hu (P : Poly) : U P = W P + (W A / A.eval (-b)) * liftDelta b P := by rfl
  have hUA : U A = 0 := by
    change W A + (W A / A.eval (-b)) * (A.eval b - A.eval (-b)) = 0
    rw [hA, zero_sub, mul_neg, div_mul_cancel₀ _ hn, add_neg_cancel]
  have hl (P : Poly) : U (sqFactor b * P) = L P := by
    rw [hu, hwl, lift_delta_zero, mul_zero, add_zero]
  refine ⟨U, ?_, ?_, lift_test_reduce L U A A' b ha hUA hl he, hl⟩
  · intro P
    rw [hu, hu P, hw P, lift_delta_odd b P]
    ring
  · obtain ⟨P, hp, hk⟩ := hf
    refine ⟨sqFactor b * P, mul_ne_zero (lift_sqFactor_ne b) hp, ?_⟩
    intro Q
    rw [mul_assoc, hl, hk Q]

end UniformOddZeta
