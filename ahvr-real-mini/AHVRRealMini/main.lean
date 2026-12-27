import AHVRRealMini.Spine.Landau

/- Modified 27 December 2026 from AHVRRealCompleteness r2 and
RHNative.FromCompactArithmetic. See SOURCES.md. -/
open DirichletCharacter RHNative

theorem AHVRRealMini.main (h : AHVRRealMini.CX_COMPLETENESS_R) : RiemannHypothesis := by
  apply riemannHypothesis_of_zeroFreeRightStrip
  intro s hs hslt hz
  have hs1 : s ≠ 1 := fun h => (ne_of_lt hslt) (by simp [h])
  have hinduced : entireL (1 : DirichletCharacter ℂ 18480) s = 0 := by
    have hprincipal : entireL (1 : DirichletCharacter ℂ 18480) = LFunctionTrivChar₁ 18480 := by
      simp [entireL]
    rw [hprincipal, LFunctionTrivChar₁, Function.update_of_ne hs1]
    simp only [LFunctionTrivChar_eq_mul_riemannZeta (N := 18480) hs1, hz, mul_zero]

  let ε : ℝ := (s.re - 1 / 2) / 64
  have hε : 0 < ε / 6 ∧ ε < 1 / 100 := by
    dsimp [ε]
    constructor <;> linarith
  have hβ : 1 / 2 < 8 * ε + (2 : ℝ)⁻¹ := by dsimp [ε]; linarith
  have hgap : 8 * ε + (2 : ℝ)⁻¹ < s.re := by dsimp [ε]; linarith
  have hu : IsUnit (9239 : ZMod 18480) :=
    .of_mul_eq_one (9239 : ZMod 18480) (by
      change (9239 * 9239 : Fin 18480) = 1
      exact Fin.ext rfl)

  refine AHVRRealMini.nonzero h hβ hu (fun d hd ↦ ?_) s hgap
    (1 : DirichletCharacter ℂ 18480) hinduced
  have hd' : 18480 ∣ 2 * (d.1 + 1) ∧ ¬ 18480 ∣ d.1 + 1 := by
    simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_add, Nat.cast_two, Nat.cast_one, hd]
    change (2 * (9239 + 1) : Fin 18480) = 0 ∧ (9239 + 1 : Fin 18480) ≠ 0
    exact ⟨Fin.ext rfl, fun e => Nat.succ_ne_zero 9239 (congrArg Fin.val e)⟩
  let P : Parameters := ⟨18480, d.1, dvd_refl _, d.2, hd'⟩
  exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩,
    CompactPrimeError.eventually_primeError_le_rpow P hε⟩
